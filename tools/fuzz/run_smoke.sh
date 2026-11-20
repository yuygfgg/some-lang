#!/bin/sh
# Small differential smoke run. Set FUZZ_SEED to repeat a run.
#
# Generated data stays in a temporary directory.

set -u

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/../.." && pwd)
BIN=${FUZZ_BINARY:-"$ROOT/target/debug/some-lang"}
TIMEOUT=${FUZZ_TIMEOUT:-5}
VARIANTS=${FUZZ_VARIANTS:-200}
SEED=${FUZZ_SEED:-$(python3 -c 'import secrets; print(secrets.randbits(64))')}
SEMANTIC_CASES=${FUZZ_SEMANTIC_CASES:-200}
JOBS=${FUZZ_JOBS:-4}

if [ ! -x "$BIN" ]; then
    echo "error: compiler binary not found or not executable: $BIN" >&2
    echo "build it with 'cargo build' or set FUZZ_BINARY" >&2
    exit 2
fi

OUT=$(python3 -c 'import tempfile; print(tempfile.mkdtemp(prefix="some-lang-smoke-"))') || exit 2
FAIL=0
echo "smoke seed: $SEED"
echo "smoke output: $OUT"

run_stage() {
    name=$1
    shift
    echo
    echo "== $name"
    "$@"
    status=$?
    if [ "$status" -ne 0 ]; then
        echo "stage failed: $name (exit $status)"
        FAIL=1
    fi
    return "$status"
}

run_stage "check generated programs against expected output" \
    python3 "$SCRIPT_DIR/verify.py" --root "$ROOT" --binary "$BIN" \
    --out "$OUT" --seed "$SEED" --limit "$SEMANTIC_CASES" \
    --timeout "$TIMEOUT" --jobs "$JOBS"

run_stage "extract seeds" \
    python3 "$SCRIPT_DIR/extract.py" --root "$ROOT" --out "$OUT"

run_stage "baseline accepted seeds" \
    python3 "$SCRIPT_DIR/baseline.py" --root "$ROOT" --binary "$BIN" \
    --out "$OUT" --seeds "$OUT/seeds" --timeout "$TIMEOUT" --jobs "$JOBS"

run_stage "generate $VARIANTS variants" \
    python3 "$SCRIPT_DIR/mutate.py" --root "$ROOT" --out "$OUT" \
    --seeds "$OUT/seeds" --baseline "$OUT/baseline.json" \
    --limit "$VARIANTS" --seed "$SEED" --strategy mixed

run_stage "run variants with determinism" \
    python3 "$SCRIPT_DIR/run_variants.py" --root "$ROOT" --binary "$BIN" \
    --out "$OUT" --dir "$OUT/variants" --limit "$VARIANTS" \
    --timeout "$TIMEOUT" --jobs "$JOBS" --determinism

echo
echo "smoke output: $OUT"
if [ "$FAIL" -eq 0 ]; then
    echo "SMOKE: PASS"
    exit 0
fi
echo "SMOKE: FAIL (a real finding or expectation mismatch was detected)"
exit 1
