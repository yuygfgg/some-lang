#!/usr/bin/env python3
"""Run the second-round semantic battery (thin wrapper over run_areas)."""

from __future__ import annotations

import sys

import run_areas


def main() -> int:
    argv = sys.argv[1:]

    def has(name: str) -> bool:
        return any(item == name or item.startswith(name + "=") for item in argv)

    if not has("--suite"):
        argv += ["--suite", "battery2"]
    if not has("--results-name"):
        argv += ["--results-name", "battery2_results.json"]
    sys.argv = [sys.argv[0]] + argv
    return run_areas.main()


if __name__ == "__main__":
    raise SystemExit(main())
