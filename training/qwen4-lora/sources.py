"""Restore the NVIDIA subset from pinned public files. Never run example code."""

import gzip
import importlib
import json
import os
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CACHE = ROOT / ".cache"


def checksum(path):
    with path.open("rb") as stream:
        from hashlib import file_digest

        return file_digest(stream, "sha256").hexdigest()


def materialize(path, entry, offline):
    """Verify a cached file or fetch the pinned prefix into a new file."""
    digest = entry["sha256"]
    if path.exists():
        if checksum(path) != digest:
            raise ValueError(f"Unexpected contents in {path}")
        return
    if offline:
        raise FileNotFoundError(path)

    import httpx

    repo = ("datasets/" if "records" in entry else "") + entry["repo"]
    url = f"https://huggingface.co/{repo}/resolve/{entry['revision']}/{entry['file']}"
    size = entry["size"]
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        part = Path(tmp) / "download"
        headers = {"Range": f"bytes=0-{size-1}"} if entry.get("prefix") else {}
        print(f"Fetching {entry['file']} ({size:,} bytes)", flush=True)
        with httpx.stream(
            "GET", url, headers=headers, follow_redirects=True, timeout=120
        ) as resp:
            resp.raise_for_status()
            remaining = size
            with part.open("wb") as out:
                for chunk in resp.iter_bytes():
                    piece = chunk[:remaining]
                    out.write(piece)
                    remaining -= len(piece)
                    if not remaining:
                        break
        if remaining or checksum(part) != digest:
            raise ValueError(f"Content differs from pinned revision for {path.name}")
        part.replace(path)


def encoder_for(folder, files, offline):
    """Load the pinned tokenizer from a verified directory without extra plugins."""
    import types

    for name, entry in files.items():
        materialize(folder / name, entry, offline)
    os.environ["HF_HUB_OFFLINE"] = "1"
    os.environ["TIKTOKEN_CACHE_DIR"] = ""
    os.environ["TRANSFORMERS_VERBOSITY"] = "error"
    # Only import the two verified source files. Do not run a package initializer.
    package = types.ModuleType("_pinned_qwen")
    package.__path__ = [str(folder.resolve())]
    sys.modules[package.__name__] = package
    module = importlib.import_module(".tokenization_qwen4", package.__name__)
    tok = module.Qwen4Tokenizer.from_pretrained(folder, local_files_only=True)
    return module.Qwen4ChatEncoder(tok)


def call(item):
    fn = item["function"]
    args = fn["arguments"]
    return dict(
        name=fn["name"], arguments=json.loads(args) if isinstance(args, str) else args
    )


def software(messages):
    aliases = {
        "file_path": "path",
        "old_string": "oldString",
        "new_string": "newString",
        "replace_all": "replaceAll",
    }
    for msg in messages:
        row = dict(role=msg["role"], content=msg["content"] or "")
        if msg["role"] == "assistant":
            if msg["reasoning_content"]:
                row["reasoning_content"] = msg["reasoning_content"]
            if msg["tool_calls"]:
                (op,) = map(call, json.loads(msg["tool_calls"]))
                name, args = op["name"], op["arguments"]
                if name == "finish":
                    row["content"] = args.get("message") or row["content"]
                else:
                    data = {
                        aliases.get(k, k): v
                        for k, v in args.items()
                        if k not in ("is_input", "security_risk", "description")
                    }
                    name = {"bash": "shell", "list_dir": "read"}.get(name, name)
                    row["tool_calls"] = [dict(name=name, arguments=data)]
        yield row


def opencode(example):
    messages = []
    names = {"read", "glob", "grep", "edit", "write", "bash"}
    for msg in example["messages"]:
        if msg["role"] == "tool":
            messages.extend(
                dict(role="tool", content=p["output"]["value"]) for p in msg["content"]
            )
            continue
        row = dict(role=msg["role"], content=msg.get("content") or "")
        if msg.get("tool_calls"):
            row["tool_calls"] = [call(c) for c in msg["tool_calls"]]
            names.update(c["name"] for c in row["tool_calls"])
        messages.append(row)
    tools = [
        dict(
            type="function",
            function=dict(
                name=t["id"],
                description=t["description"],
                parameters=t["inputSchema"]["jsonSchema"],
            ),
        )
        for t in example["tools"]
        if t["id"] in names
    ]
    return messages, tools


def exercise(messages, source):
    lang = source[3:]
    (code,) = re.findall(r"```" + lang + r"\n(.*?)```", messages[-1]["content"], re.S)
    user = messages[-2]["content"]
    if lang == "cpp":
        task = user.split("// Your code here\n```\n\n", 1)[1].strip()
        prompt = (
            "Solve this problem in C++. Read from standard input and write to standard output. Return only a fenced C++ program.\n\n"
            + task
        )
    else:
        task = user.partition("\n####")[0].strip()
        (template,) = re.findall(
            r"```(?:python)?\n(.*?)```", messages[-4]["content"], re.S
        )
        prompt = (
            task
            + "\n\nImplement the following Python interface using the standard library. Preserve the names. Return only a fenced Python code block.\n\n```python\n"
            + template.rstrip()
            + "\n```"
        )
    return [
        {"role": "user", "content": prompt},
        {"role": "assistant", "content": f"```{lang}\n{code.strip()}\n```"},
    ]


def render(encoder, raw, source, tools):
    msgs = raw["messages"]
    if source == "general_chat":
        msgs = [m for m in msgs if m["role"] != "system" or m["content"]]
        tools = None
    elif source == "general_swe":
        msgs = list(software(msgs))
    elif source == "general_tools":
        msgs, tools = opencode(raw)
    elif source in ("nv_python", "nv_cpp"):
        msgs, tools = exercise(msgs, source), None
    else:
        raise ValueError(source)
    # The original exporter sorted tool and message keys before rendering.
    msgs, tools = json.loads(json.dumps([msgs, tools], sort_keys=True))
    effort = "high" if source in ("general_chat", "general_swe") else "off"
    return encoder.render_tokens(
        msgs, tools=tools, reasoning_effort=effort, preserve_thinking=True
    )


def records(path):
    if path.suffix == ".parquet":
        import pyarrow.parquet as pq

        for batch in pq.ParquetFile(path).iter_batches(
            batch_size=32, use_threads=False
        ):
            yield from batch.to_pylist()
    else:
        with path.open("rb") as stream:
            yield from map(json.loads, stream)


def restore(cache=CACHE, offline=False):
    """Reconstruct the external examples using one-based record numbers."""
    from corpus import identifier, read_lock

    lock = read_lock("external.json")
    model = encoder_for(cache / "qwen4", lock["tokenizer"], offline)
    path = cache / "external.jsonl.gz"
    with tempfile.TemporaryDirectory(dir=cache) as tmp:
        output = Path(tmp) / path.name
        with gzip.open(output, "wt", encoding="utf-8") as stream:
            for file in lock["sources"]:
                source = cache / "sources" / file["file"].replace("/", "-")
                materialize(source, file, offline)
                wanted = {entry["line"]: entry for entry in file["records"]}
                for number, raw in enumerate(records(source), 1):
                    spec = wanted.pop(number, None)
                    if spec is None:
                        continue
                    tokens = render(model, raw, file["source"], lock["tools"])
                    key = identifier(file["source"], tokens, spec["labels"])
                    if key != spec["id"]:
                        raise ValueError(
                            f"Unexpected token sequence in {source.name}, row {number}"
                        )
                    row = dict(
                        id=key,
                        source=file["source"],
                        text=model.tok.model.decode(tokens, errors="strict"),
                        tokens=tokens,
                        labels=spec["labels"],
                    )
                    print(
                        json.dumps(row, ensure_ascii=False, separators=(",", ":")),
                        file=stream,
                    )
                    if not wanted:
                        break
                if wanted:
                    raise ValueError(f"Missing records in {source.name}")
        output.replace(path)
    return path
