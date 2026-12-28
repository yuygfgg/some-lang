"""Exercise the paid control flow with fake clients and tiny local arrays."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch, call

import numpy as np

from corpus import Example, identifier, manifest, read_lock, validate
from train import train, verify_requests


class Replay(unittest.TestCase):
    def setUp(self):
        self.example = Example(
            "sft", np.array([9, 1, 7, 3, 5], dtype="<i4"), [[2, 3, 1], [3, 5, 4]]
        )
        self.rows = {"row": self.example}
        self.tiny = [{"lr": 0.0001, "rows": [["row", 1.0]]}]

    def test_shift_and_quarter_weight(self):
        np.testing.assert_array_equal(self.example.weights(1), [0, 0.25, 1, 1])
        verify_requests(self.rows, [({"name": "fixture"}, self.tiny)])

    def test_content_key_includes_intervals(self):
        a = self.example
        self.assertNotEqual(
            identifier(a.source, a.tokens, a.labels),
            identifier(a.source, a.tokens, [[1, 5, 4]]),
        )

    def test_cannot_change_schedule(self):
        stage = manifest()["stages"][0]
        batches = read_lock("foundation.json")
        batches[0]["lr"] = 0
        with self.assertRaisesRegex(ValueError, "learning rate"):
            validate(stage, batches, {})

    def test_selected_epochs(self):
        stages = manifest()["stages"]
        self.assertEqual([s["steps"] for s in stages], [70, 78, 24, 12, 78, 16])
        self.assertEqual(
            [s["schedule_steps"] for s in stages], [70, 156, 24, 12, 78, 16]
        )
        self.assertEqual(sum(s["totals"]["targets"] for s in stages), 17169433)
        self.assertEqual(sum(s["totals"]["inputs"] for s in stages), 51530047)

    @patch("train.tinker.ServiceClient")
    def test_weights_only_chain(self, api):
        service = api.return_value.__enter__.return_value
        client = Mock()
        client.get_console_url.return_value = "test"
        service.create_lora_training_client.return_value.result.return_value = client
        service.create_training_client_from_state.return_value.result.return_value = (
            client
        )
        client.forward_backward.return_value.result.return_value.metrics = {
            "loss:sum": 0.5
        }
        names = []

        def snapshot(name):
            names.append(name)
            future = Mock()
            future.result.return_value.path = "test-" + str(len(names))
            return future

        client.save_weights_for_sampler.side_effect = snapshot
        plan = [
            (s, self.tiny * (8 if s["name"] == "review" else 1))
            for s in manifest()["stages"]
        ]
        with TemporaryDirectory() as tmp, patch("builtins.print"):
            path = Path(tmp)
            self.assertEqual(train(self.rows, plan, path, None), "test-7")
            self.assertEqual(train(self.rows, plan, path, None), "test-7")
        self.assertEqual(api.call_count, 6)
        self.assertEqual(names, ["final"] * 5 + ["sample-0008", "final"])
        self.assertEqual(client.optim_step.call_count, 13)
        self.assertEqual(
            service.create_training_client_from_state.call_args_list,
            [
                call("test-" + str(i), base_model=plan[i][0]["model"])
                for i in range(1, 6)
            ],
        )
        service.create_training_client_from_state_with_optimizer.assert_not_called()

    def test_incomplete_run(self):
        stage = manifest()["stages"][0]
        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            (path / stage["name"]).mkdir()
            with self.assertRaisesRegex(SystemExit, "Incomplete"):
                train(self.rows, [(stage, self.tiny)], path, None)


if __name__ == "__main__":
    unittest.main()
