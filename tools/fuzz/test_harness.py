import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import harness


class HarnessTests(unittest.TestCase):
    def test_run_program_enables_mir_test_output(self):
        binary, source = Path("compiler"), Path("input.lang")
        with patch.object(harness, "run_cmd") as run:
            harness.run_program(binary, source, 1)
            run.assert_called_once_with(binary, ["run", "--test-output", source], 1)

    def test_runtime_budget_class_uses_the_stderr_diagnostic(self):
        success = {"rc": 0, "out": b"", "err": b"", "timeout": False}
        for err, expected in [(b"error[R004]: runtime capacity limit reached", []),
                              (b"error[I002]: cannot read file", ["accepted_run_nonzero"])]:
            limited = dict(success, rc=2, err=err, out=b"error[R004]: user output")
            with self.subTest(err=err), patch.object(harness, "run_cmd", side_effect=[success, limited]):
                record = harness.audit_program(Path("compiler"), Path("input.lang"), 1, dumps=False)
                self.assertEqual([item["kind"] for item in record["anomalies"]], expected)

    def test_fixed_probe_reports_wrong_semantics(self):
        success = {"rc": 0, "out": b"", "err": b"", "timeout": False}
        for expected, kind in [
            (harness.REJECTS, "wrong_check_result"),
            (harness.ABORTS, "wrong_run_result"),
            (harness.Expected(stdout="42"), "wrong_stdout"),
        ]:
            with self.subTest(kind=kind), patch.object(
                harness, "run_cmd", return_value=success
            ):
                result = harness.audit_program(
                    Path("compiler"), Path("input.lang"), 1, dumps=False, expected=expected
                )
                self.assertEqual([item["kind"] for item in result["anomalies"]], [kind])

    def test_external_baseline_uses_its_own_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            seed = base / "seed.lang"
            seed.touch()
            baseline = base / "baseline.json"
            harness.write_json(baseline, {"valid": ["seed.lang"]})
            self.assertEqual(harness.load_seeds(baseline, base / "other"), [seed.resolve()])
            seed.unlink()
            with self.assertRaisesRegex(SystemExit, "seed file not found"):
                harness.load_seeds(baseline, base / "other")
