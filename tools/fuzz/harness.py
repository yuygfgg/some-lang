#!/usr/bin/env python3
"""Shared utilities for the some-lang differential fuzz harness.

The harness is repository-relative by default.  Generated files go under
``--out`` (a temporary directory when it is not supplied) and are never part of
the source tree.  Nothing in this module hard-codes a user or checkout path.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Sequence

EXIT_SUCCESS = 0
EXIT_SOURCE_REJECTED = 1
EXIT_USAGE_IO_RESOURCE_LIMIT = 2
EXIT_SOURCE_ABORT = 3
EXIT_INTERNAL_DEFECT = 4

DEFAULT_TIMEOUT = 10.0
DEFAULT_SEED = 20261119
DEFAULT_JOBS = 4
DUMP_MODES = ("mir", "schema", "analysis")


@dataclass(frozen=True)
class Expected:
    check: int = EXIT_SUCCESS
    run: Optional[int] = EXIT_SUCCESS
    stdout: str = ""


REJECTS = Expected(check=EXIT_SOURCE_REJECTED, run=None)
ABORTS = Expected(run=EXIT_SOURCE_ABORT)


def repository_root() -> Path:
    """Return the checkout root for a script living in ``tools/fuzz``."""
    return Path(__file__).resolve().parents[2]


def make_parser(
    description: str,
    *,
    limit: int = 0,
    timeout: float = DEFAULT_TIMEOUT,
    seed: int = DEFAULT_SEED,
) -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument(
        "--root",
        type=Path,
        default=None,
        help="repository root (default: the checkout containing this script)",
    )
    parser.add_argument(
        "--binary",
        type=Path,
        default=None,
        help="compiler executable (default: <root>/target/debug/some-lang)",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="output directory (default: a fresh temporary directory)",
    )
    parser.add_argument("--timeout", type=float, default=timeout)
    parser.add_argument(
        "--limit",
        type=int,
        default=limit,
        help="maximum number of programs to process (0 means no limit)",
    )
    parser.add_argument("--seed", type=int, default=seed)
    parser.add_argument("--jobs", type=int, default=DEFAULT_JOBS)
    parser.add_argument("--verbose", action="store_true")
    return parser


def resolve_common(args: argparse.Namespace, prefix: str) -> argparse.Namespace:
    """Resolve the common path options and create the output directory."""
    args.root = (args.root or repository_root()).expanduser().resolve()
    binary = args.binary if args.binary is not None else Path("target/debug/some-lang")
    if not binary.is_absolute():
        binary = args.root / binary
    args.binary = binary.expanduser().resolve()
    if args.out is None:
        args.out = Path(tempfile.mkdtemp(prefix=prefix + "-"))
    args.out = args.out.expanduser().resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    args.jobs = max(1, int(args.jobs))
    args.limit = max(0, int(args.limit))
    return args


def require_binary(binary: Path) -> None:
    if not Path(binary).is_file():
        raise SystemExit(
            "error: compiler binary not found: %s\n"
            "build it with `cargo build` or pass --binary" % binary
        )


def run_cmd(
    binary: Path,
    argv: Sequence[Any],
    timeout: float,
    cwd: Optional[Path] = None,
) -> Dict[str, Any]:
    """Run the compiler and return a JSON-friendly result dictionary."""
    cmd = [str(binary)] + [str(item) for item in argv]
    started = time.monotonic()
    try:
        completed = subprocess.run(
            cmd,
            capture_output=True,
            timeout=timeout,
            cwd=str(cwd) if cwd is not None else None,
        )
        return {
            "argv": cmd,
            "rc": completed.returncode,
            "out": completed.stdout,
            "err": completed.stderr,
            "timeout": False,
            "seconds": round(time.monotonic() - started, 3),
        }
    except subprocess.TimeoutExpired as exc:
        return {
            "argv": cmd,
            "rc": None,
            "out": exc.stdout or b"",
            "err": exc.stderr or b"",
            "timeout": True,
            "seconds": round(time.monotonic() - started, 3),
        }
    except FileNotFoundError:
        raise SystemExit(
            "error: compiler binary not found or not executable: %s" % binary
        )


def check_program(binary: Path, path: Path, timeout: float) -> Dict[str, Any]:
    return run_cmd(binary, ["check", path], timeout)


def run_program(binary: Path, path: Path, timeout: float) -> Dict[str, Any]:
    return run_cmd(binary, ["run", path], timeout)


def dump_program(
    binary: Path, mode: str, path: Path, timeout: float
) -> Dict[str, Any]:
    return run_cmd(binary, ["dump", mode, path], timeout)


def exit_class(result: Dict[str, Any]) -> str:
    if result.get("timeout"):
        return "timeout"
    rc = result.get("rc")
    if rc is None:
        return "unknown"
    if rc < 0:
        return "signal%d" % (-rc)
    if rc in (101, 134, 137):
        return "crash"
    return "rc%d" % rc


def is_crash(result: Dict[str, Any]) -> bool:
    if result.get("timeout"):
        return False
    rc = result.get("rc")
    return rc is not None and (rc < 0 or rc in (101, 134, 137))


def is_internal_defect(result: Dict[str, Any]) -> bool:
    return not result.get("timeout") and result.get("rc") == EXIT_INTERNAL_DEFECT


def short_bytes(value: Any, limit: int = 400) -> str:
    if isinstance(value, bytes):
        text = value.decode("utf-8", "replace")
    else:
        text = str(value or "")
    text = text.strip()
    if len(text) > limit:
        return text[:limit] + "..."
    return text


def record_path(path: Path, base: Path) -> str:
    path = Path(path).resolve()
    try:
        return path.relative_to(Path(base).resolve()).as_posix()
    except ValueError:
        return str(path)


def resolve_record(value: str, base: Path) -> Path:
    path = Path(value)
    if path.is_absolute():
        return path
    return (Path(base) / path).resolve()


def collect_lang(path: Path) -> List[Path]:
    path = Path(path)
    if path.is_file():
        return [path]
    if not path.exists():
        return []
    return sorted(path.rglob("*.lang"))


def load_seeds(baseline: Optional[Path], directory: Path) -> List[Path]:
    if baseline is None:
        seeds = collect_lang(directory)
    else:
        with baseline.open(encoding="utf-8") as handle:
            seeds = [resolve_record(item, baseline.parent) for item in json.load(handle)["valid"]]
    if not seeds:
        raise SystemExit("error: no seeds found in %s" % (baseline or directory))
    for path in seeds:
        if not path.is_file():
            raise SystemExit("error: seed file not found: %s" % path)
    return sorted(seeds)


def load_manifest(path: Path, out: Optional[Path] = None) -> List[Dict[str, Any]]:
    def resolve_entry(value: str) -> Path:
        current = resolve_record(value, path.parent)
        if current.exists() or out is None:
            return current
        return resolve_record(value, out)

    with open(path, "r", encoding="utf-8") as handle:
        data = json.load(handle)
    if isinstance(data, dict):
        data = data.get("cases", [])
    cases: List[Dict[str, Any]] = []
    for item in data:
        entry = dict(item)
        if "file" in entry:
            entry["path"] = resolve_entry(entry["file"])
        if "base" in entry:
            entry["base_path"] = resolve_entry(entry["base"])
        cases.append(entry)
    return cases


def write_json(path: Path, value: Any) -> None:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w", encoding="utf-8") as handle:
        json.dump(value, handle, indent=2, sort_keys=True)
        handle.write("\n")


def write_jsonl(path: Path, rows: Iterable[Dict[str, Any]]) -> None:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w", encoding="utf-8") as handle:
        for row in rows:
            handle.write(json.dumps(row, sort_keys=True) + "\n")


def anomaly(
    kind: str,
    stage: str,
    result: Optional[Dict[str, Any]] = None,
    **extra: Any,
) -> Dict[str, Any]:
    item: Dict[str, Any] = {"kind": kind, "stage": stage}
    if result is not None:
        item["exit_class"] = exit_class(result)
        item["rc"] = result.get("rc")
        item["timeout"] = bool(result.get("timeout"))
        item["seconds"] = result.get("seconds")
        item["stderr"] = short_bytes(result.get("err"))
        item["stdout"] = short_bytes(result.get("out"))
    item.update(extra)
    return item


def audit_program(
    binary: Path,
    path: Path,
    timeout: float,
    *,
    dumps: bool = True,
    determinism: bool = False,
    dump_modes: Sequence[str] = DUMP_MODES,
    allow_source_abort: bool = True,
    expected: Optional[Expected] = None,
) -> Dict[str, Any]:
    """Check/run/dump one program and return all anomalies.

    A successful ``check`` followed by a ``run`` exit other than 0 (and,
    normally, 3 for a deliberate source abort) is a finding.  Compiler panics,
    signals, timeouts, dump failures, and nondeterministic dumps are findings
    too.
    """
    path = Path(path)
    record: Dict[str, Any] = {
        "file": str(path),
        "check": None,
        "run": None,
        "dumps": {},
        "anomalies": [],
    }
    findings: List[Dict[str, Any]] = record["anomalies"]

    checked = check_program(binary, path, timeout)
    record["check"] = {
        "rc": checked.get("rc"),
        "timeout": bool(checked.get("timeout")),
        "exit_class": exit_class(checked),
        "seconds": checked.get("seconds"),
    }
    if checked.get("timeout"):
        findings.append(anomaly("check_timeout", "check", checked))
        return record
    if is_crash(checked):
        findings.append(anomaly("check_crash", "check", checked))
        return record
    if is_internal_defect(checked):
        findings.append(anomaly("check_internal_defect", "check", checked))
        return record
    if checked.get("rc") not in (
        EXIT_SUCCESS,
        EXIT_SOURCE_REJECTED,
        EXIT_USAGE_IO_RESOURCE_LIMIT,
        EXIT_SOURCE_ABORT,
        EXIT_INTERNAL_DEFECT,
    ):
        findings.append(anomaly("check_unexpected_exit", "check", checked))
        return record
    if expected is not None and checked["rc"] != expected.check:
        findings.append(anomaly("wrong_check_result", "check", checked, expected=expected.check))
        return record
    if checked.get("rc") != EXIT_SUCCESS:
        return record

    ran = run_program(binary, path, timeout)
    record["run"] = {
        "rc": ran.get("rc"),
        "timeout": bool(ran.get("timeout")),
        "exit_class": exit_class(ran),
        "seconds": ran.get("seconds"),
    }
    if ran.get("timeout"):
        findings.append(anomaly("run_timeout", "run", ran))
    elif is_crash(ran):
        findings.append(anomaly("run_crash", "run", ran))
    elif ran.get("rc") == EXIT_INTERNAL_DEFECT:
        text = (ran.get("err") or b"") + (ran.get("out") or b"")
        lowered = text.decode("utf-8", "replace").lower()
        if "accepted program violated a concrete resource rule" in lowered:
            kind = "soundness_runtime_violation"
        elif "malformed mir" in lowered:
            kind = "malformed_mir"
        else:
            kind = "run_internal_defect"
        findings.append(
            anomaly(kind, "run", ran, check_zero_run_nonzero=True)
        )
    elif expected is not None:
        if ran["rc"] != expected.run:
            findings.append(anomaly("wrong_run_result", "run", ran, expected=expected.run))
        elif ran["out"] != expected.stdout.encode():
            findings.append(anomaly("wrong_stdout", "run", ran, expected=short_bytes(expected.stdout)))
    elif ran.get("rc") == EXIT_USAGE_IO_RESOURCE_LIMIT and (
        b"instruction limit" in ((ran.get("err") or b"") + (ran.get("out") or b"")).lower()
    ):
        # The CLI's finite instruction budget classifies nontermination as a
        # structured incomplete result (exit 2). That is an expected outcome for
        # a mutated program, not a soundness anomaly.
        pass
    elif ran.get("rc") != EXIT_SUCCESS and not (
        allow_source_abort and ran.get("rc") == EXIT_SOURCE_ABORT
    ):
        findings.append(
            anomaly("accepted_run_nonzero", "run", ran, check_zero_run_nonzero=True)
        )

    if dumps:
        for mode in dump_modes:
            dumped = dump_program(binary, mode, path, timeout)
            record["dumps"][mode] = {
                "rc": dumped.get("rc"),
                "timeout": bool(dumped.get("timeout")),
                "exit_class": exit_class(dumped),
                "seconds": dumped.get("seconds"),
            }
            if dumped.get("timeout"):
                findings.append(anomaly("dump_%s_timeout" % mode, "dump", dumped))
                continue
            if is_crash(dumped):
                findings.append(anomaly("dump_%s_crash" % mode, "dump", dumped))
                continue
            if dumped.get("rc") != EXIT_SUCCESS:
                findings.append(
                    anomaly("dump_%s_failed" % mode, "dump", dumped)
                )
                continue
            if determinism:
                again = dump_program(binary, mode, path, timeout)
                if again.get("timeout") or dumped.get("timeout"):
                    findings.append(
                        anomaly(
                            "dump_%s_nondeterministic" % mode,
                            "dump",
                            again,
                            first_exit_class=exit_class(dumped),
                            second_exit_class=exit_class(again),
                        )
                    )
                elif (
                    again.get("rc") != dumped.get("rc")
                    or again.get("out") != dumped.get("out")
                ):
                    findings.append(
                        anomaly(
                            "dump_%s_nondeterministic" % mode,
                            "dump",
                            again,
                            first_rc=dumped.get("rc"),
                            second_rc=again.get("rc"),
                            first_bytes=len(dumped.get("out") or b""),
                            second_bytes=len(again.get("out") or b""),
                        )
                    )

    if determinism:
        again = run_program(binary, path, timeout)
        if again.get("timeout") or ran.get("timeout"):
            findings.append(
                anomaly(
                    "run_nondeterministic",
                    "run",
                    again,
                    first_exit_class=exit_class(ran),
                    second_exit_class=exit_class(again),
                )
            )
        elif again.get("rc") != ran.get("rc") or again.get("out") != ran.get("out"):
            findings.append(
                anomaly(
                    "run_nondeterministic",
                    "run",
                    again,
                    first_rc=ran.get("rc"),
                    second_rc=again.get("rc"),
                    first_bytes=len(ran.get("out") or b""),
                    second_bytes=len(again.get("out") or b""),
                )
            )

    return record


def print_anomalies(records: Iterable[Dict[str, Any]], limit: int = 40) -> int:
    count = 0
    for record in records:
        for item in record.get("anomalies", []):
            count += 1
            if count <= limit:
                print(
                    "  %s: %s (%s)"
                    % (
                        record.get("file"),
                        item.get("kind"),
                        item.get("stderr", "").splitlines()[0]
                        if item.get("stderr")
                        else item.get("exit_class", ""),
                    )
                )
    if count > limit:
        print("  ... %d more anomalies in the JSONL log" % (count - limit))
    return count
