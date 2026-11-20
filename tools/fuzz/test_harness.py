import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import harness


class HarnessTests(unittest.TestCase):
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
