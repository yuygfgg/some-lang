#!/usr/bin/env python3
"""Give a local chat model the skill and a single isolated compiler tool (Linux)."""

import argparse
import http.client
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SKILL = ROOT / "skills/some-lang"
STD = ROOT / "std"
COMPILER = ROOT / "target/release/some-lang"
# For post-session verification only. These are never sent to the model.
OUTPUTS = [
    "1 2\nnone\n", "15\nbad first\n", "371\n", "AB3Z\n2\n", "3\n",
    "empty\n", "12\n18\nnone\n", "9\n7\n", "5\n2\n-1\n", "8\n",
]
STDIN_CASES = [
    # Input, required stdout, keep stdin open until the process exits.
    ("\n\n", "empty\n", False),
    ("-99\n-3\n\n-42", "-3\n", False),
    ("1\n\n123456789", "123456789\n", False),
    ("1\nx\n", "error\n", True),
    ("bad", "error\n", False),
]
RUN = {
    "type": "function",
    "function": {
        "name": "run_program",
        "description": (
            "Save or replace source files in an isolated directory, compile and run main.lang, "
            "and return the run_id, exit code, stdout, and diagnostics. All .c files are linked "
            "automatically. Omitted unchanged files keep their previous version. Pass only stdin to retest."
        ),
        "parameters": {
            "type": "object",
            "properties": {
                "main": {"type": "string", "description": "Complete source of main.lang; required the first time"},
                "extra": {
                    "type": "array",
                    "description": "Additional .lang modules or .c files",
                    "items": {
                        "type": "object",
                        "properties": {"name": {"type": "string"}, "source": {"type": "string"}},
                        "required": ["name", "source"],
                    },
                },
                "stdin": {"type": "string", "description": "Input provided to the program; defaults to the empty string and ends with EOF"},
            },
        },
    },
}
SUBMIT = {
    "type": "function",
    "function": {
        "name": "submit",
        "description": "Submit all source files for the specified run_id and end the task. Choose the version that satisfies the problem statement.",
        "parameters": {
            "type": "object",
            "properties": {"run_id": {"type": "integer", "description": "The version number returned by run_program"}},
            "required": ["run_id"],
        },
    },
}


def execute(folder, stdin="", native=False, *, keep_open=False):
    # Never mount the checkout, history, host /tmp or other tasks. The compiler
    # embeds the SDK. Even checking source can execute metaprograms and C.
    box = [
        "bwrap", "--unshare-all", "--die-with-parent", "--new-session", "--clearenv",
        "--setenv", "PATH", "/usr/bin", "--setenv", "HOME", "/tmp",
        "--ro-bind", "/usr", "/usr", "--symlink", "usr/lib64", "/lib64",
        "--symlink", "usr/lib", "/lib", "--symlink", "usr/bin", "/bin",
        "--proc", "/proc", "--dev", "/dev", "--size", str(256 << 20), "--tmpfs", "/tmp",
        "--ro-bind", str(COMPILER), "/compiler", "--ro-bind", str(folder), "/src",
        "--chdir", "/tmp",
    ]
    if Path("/etc/alternatives/ld").is_symlink():
        box += ["--symlink", str(Path("/usr/bin/ld").resolve()), "/etc/alternatives/ld"]
    args = ["/src/main.lang"]
    for source in sorted(folder.glob("*.c")):
        args += ["--c-shim", "/src/" + source.name]
    command = ["/compiler", "run", *args]
    if native:
        command = ["/bin/sh", "-c", '/compiler build "$@" -o app && exec ./app', "build", *args]
    command = [*box, "prlimit", "--cpu=20", "--fsize=67108864", "--", *command]
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        try:
            if keep_open:
                # Only used by the judge for one short, invalid line. A reader
                # waiting for EOF instead of exiting immediately would hang.
                reader, writer = os.pipe()
                with os.fdopen(reader, "rb") as pipe, os.fdopen(writer, "wb") as sender:
                    sender.write(stdin.encode())
                    sender.flush()
                    result = subprocess.run(command, stdin=pipe, stdout=out, stderr=err, timeout=10)
            else:
                result = subprocess.run(command, input=stdin.encode(), stdout=out, stderr=err, timeout=30)
        except subprocess.TimeoutExpired:
            return {"error": "timeout"}
        out.seek(0)
        err.seek(0)
        return {"exit": result.returncode, "stdout": out.read(4096).decode(errors="replace"),
                "stderr": err.read(4096).decode(errors="replace").replace(str(ROOT), "<sdk>")}


def run_program(folder, main=None, extra=(), stdin=""):
    files = {entry["name"]: entry["source"] for entry in extra}
    if main is not None:
        files["main.lang"] = main
    if not isinstance(stdin, str) or not all(
        isinstance(body, str) and re.fullmatch(r"[A-Za-z0-9_-]+\.(lang|c)", name)
        for name, body in files.items()
    ):
        return {"error": "Expected string stdin, simple .lang/.c filenames and source strings"}
    for name, body in files.items():
        (folder / name).write_text(body, encoding="utf-8")
    if not (folder / "main.lang").is_file():
        return {"error": "Please supply main"}
    return execute(folder, stdin)


def completion(messages):
    body = dict(model="Qwen4-35B-A3B", messages=messages, tools=[RUN, SUBMIT], temperature=0,
                reasoning_effort="low", max_tokens=8192)
    conn = http.client.HTTPConnection("127.0.0.1", 8080, timeout=300)
    try:
        conn.request("POST", "/v1/chat/completions", json.dumps(body, ensure_ascii=False).encode(),
                     {"Content-Type": "application/json"})
        response = conn.getresponse()
        if response.status != 200:
            raise RuntimeError(response.read(500))
        return json.load(response)["choices"][0]["message"]
    finally:
        conn.close()


def evaluate(folder, prompt):
    work = folder / "work"
    work.mkdir(parents=True)
    runs = {}
    messages = [{"role": "user", "content": prompt}]
    for turn in range(1, 17):
        reply = completion(messages)
        messages.append(reply)
        calls = reply.get("tool_calls") or []
        for call in calls:
            fn = call["function"]
            try:
                args = json.loads(fn["arguments"])
                if fn["name"] == "run_program":
                    result = run_program(work, **args)
                    run_id = len(runs) + 1
                    runs[run_id] = shutil.copytree(work, folder / str(run_id))
                    result["run_id"] = run_id
                elif fn["name"] == "submit":
                    run_id = args["run_id"]
                    if type(run_id) is not int or run_id not in runs:
                        raise ValueError("Unknown run_id")
                    shutil.copytree(runs[run_id], folder / "src")
                    result = {"submitted": run_id}
                else:
                    raise ValueError("Only run_program and submit are available")
            except (TypeError, ValueError, KeyError) as exc:
                result = {"error": str(exc)}
            print(folder.name, turn, str(result)[:220], flush=True)
            messages.append({"role": "tool", "tool_call_id": call["id"],
                             "content": json.dumps(result, ensure_ascii=False)})
            if "submitted" in result:
                break
        (folder / "history.json").write_text(json.dumps(messages, ensure_ascii=False, indent=2))
        if not calls or (folder / "src").exists():
            print(folder.name, "finished", turn, flush=True)
            return
    print(folder.name, "turn limit reached", flush=True)


def verify(root, numbers):
    failed = 0
    for n in numbers:
        src = root / str(n) / "src"
        cases = [("", OUTPUTS[n - 1], False)]
        if n == 6:
            cases.extend(STDIN_CASES)
        if not (src / "main.lang").is_file():
            print(n, "missing main.lang")
            failed += 1
            continue
        passed = True
        for native in (False, True):
            for stdin, expected, keep_open in cases:
                result = execute(src, stdin, native, keep_open=keep_open)
                if result.get("exit") != 0 or result["stdout"] != expected:
                    print(n, "native" if native else "run", repr(stdin), result, flush=True)
                    passed = False
        if passed:
            print(n, "ok", flush=True)
        else:
            failed += 1
    print(f"{len(numbers) - failed}/{len(numbers)} matched on both backends")
    return int(failed != 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("numbers", type=int, nargs="*", help="task numbers, default all")
    parser.add_argument("--verify", type=Path, help="replay final submissions offline from a result directory")
    args = parser.parse_args()
    text = (ROOT / "docs/tutorial-validation.md").read_text(encoding="utf-8")
    prompt = text.split("```text\n", 1)[1].split("\n```", 1)[0]
    tasks = re.findall(r"^\d+\. (.+)$", text.split("### Fixed Tasks")[1].split("###")[0], re.M)
    if len(tasks) != len(OUTPUTS):
        parser.error("task count and verification cases disagree")
    numbers = args.numbers or range(1, len(tasks) + 1)
    if any(not 1 <= n <= len(tasks) for n in numbers) or len(set(numbers)) != len(numbers):
        parser.error("expected distinct valid task numbers")
    if args.verify:
        return verify(args.verify.resolve(), numbers)
    pages = [
        *sorted((SKILL / "references").glob("*.md")),
        SKILL / "SKILL.md",
        *sorted(STD.rglob("README.md")),
    ]
    docs = "\n".join(
        f"## {p.relative_to(SKILL) if p.is_relative_to(SKILL) else p.relative_to(ROOT)}\n"
        + p.read_text(encoding="utf-8")
        for p in pages
    )
    root = Path(tempfile.mkdtemp(prefix="some-eval-"))
    print(root, flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        test = run_program(
            Path(tmp),
            'import /fmt as fmt; fn main() -> void { @(fmt::println) { "ok" }; }',
            [{"name": "test.c", "source": "int test(void) { return 0; }"}],
        )
        if test.get("exit") != 0 or test["stdout"] != "ok\n":
            raise RuntimeError(test)
    for n in numbers:
        print("starting", n, flush=True)
        evaluate(root / str(n), f"{prompt}\n\n{docs}\n\n## Task\n{tasks[n-1]}")
    return verify(root, numbers)


if __name__ == "__main__":
    raise SystemExit(main())
