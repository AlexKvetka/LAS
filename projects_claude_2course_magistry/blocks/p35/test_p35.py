import gzip
import json
import shlex
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from calibrate import calibrate, rate
from jsonl import HERE, write_atomic
from judge import Model, ModelError, valid_restatement

STUB = """
import json
import sys
from pathlib import Path

log, output = map(Path, sys.argv[1:])
request = sys.stdin.read()
with log.open("a") as f:
    f.write(json.dumps(request) + "\\n")
if len(log.read_text().splitlines()) == 1:
    sys.exit("connection reset by peer")
if request.startswith("Independently"):
    answer = {"restatement": "Every input satisfies the bound."}
elif len(log.read_text().splitlines()) == 3:
    answer = {"verdict": "bad"}
else:
    answer = {"verdict": "different", "discrepancy": "The bound is reversed."}
output.write_text(json.dumps(answer))
"""


class P35Tests(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory(dir=HERE)
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def test_cli_blinding_context_retry_and_resume(self):
        stub, log, output, controls, corpus = (
            self.root / name for name in ("stub.py", "calls", "out.jsonl", "controls", "corpus.gz")
        )
        stub.write_text(STUB)
        row = {"id": "private-id", "docstring": "Source statement cites Lib.gold (SECRET_REFERENCE_TYPE)",
               "name": "Lib.gold", "namespace": "Lib", "file": "private-file",
               "lean_type": "∀ x : Bound, alias x → x ≤ cap", "label": "corrupt"}
        write_atomic(controls, [row, row | {"id": "leak", "lean_type": "Lib.gold.aux → False"}])
        with gzip.open(corpus, "wt", encoding="utf-8") as sink:
            for name, typ, doc in [
                ("Lib.gold", "SECRET_REFERENCE_TYPE", "SECRET_REFERENCE_DOC"),
                ("Lib.Bound", "α → Prop", "Uses Lib.gold"),
                ("Else.Bound", "WRONG_NAMESPACE", None),
                ("Lib.cap", "Nat", row["docstring"]),
                ("Lib.alias", "SECRET_REFERENCE_TYPE → Prop", None),
            ]:
                sink.write(json.dumps({"name": name, "type": typ, "docstring": doc}) + "\n")
        command = [sys.executable, "-B", str(HERE / "judge.py"), str(controls),
                   "--corpus", str(corpus), "--out", str(output), "--cache", str(self.root / "cache"),
                   "--command", shlex.join([sys.executable, str(stub), str(log), "{output}"])]

        first = subprocess.run(command, capture_output=True, text=True, check=False)
        self.assertEqual(first.returncode, 1)
        self.assertEqual(json.loads(first.stderr), {
            "received": 2, "accepted": 0, "discarded": 2,
            "reasons": {"compare_invalid_model_response": 1, "reference_name_in_lean": 1},
        })
        self.assertEqual(output.read_text(), "")
        second = subprocess.run(command, capture_output=True, text=True, check=False)
        self.assertEqual(second.returncode, 1)
        self.assertEqual(json.loads(second.stderr), {
            "received": 2, "accepted": 1, "discarded": 1,
            "reasons": {"reference_name_in_lean": 1},
        })
        third = subprocess.run(command, capture_output=True, text=True, check=False)
        self.assertEqual(third.stderr, second.stderr)
        self.assertEqual(json.loads(output.read_text()), {
            "id": "private-id", "verdict": "different", "discrepancy": "The bound is reversed.",
        })
        retell, retry, compare, compare_retry = map(json.loads, log.read_text().splitlines())
        self.assertEqual(retell, retry)
        self.assertEqual(compare, compare_retry)
        self.assertNotIn("Source statement", retell)
        self.assertNotIn("WRONG_NAMESPACE", retell)
        self.assertIn("α → Prop", retell)
        self.assertIn("Uses [redacted]", retell)
        self.assertIn("Source statement cites [redacted] ([redacted])", compare)
        self.assertIn("Every input satisfies the bound.", compare)
        for request in (retell, compare):
            self.assertIn(row["lean_type"], request)
            for token in ("gold", "SECRET_REFERENCE", "private-id", "private-file", "corrupt"):
                self.assertNotIn(token, request)

    @patch("judge.time.sleep")
    @patch("judge.subprocess.run")
    def test_timeout_retries_and_does_not_enter_cache(self, run, sleep):
        run.side_effect = subprocess.TimeoutExpired(["stub"], 1)
        model = Model(["stub", "{output}"], self.root / "cache", 1, 1)
        with self.assertRaisesRegex(ModelError, "^timeout$"):
            model.call("request", valid_restatement)
        self.assertEqual(run.call_count, 2)
        sleep.assert_called_once()
        self.assertEqual(list(model.cache.iterdir()), [])

    def test_calibration_counts_and_missing_records(self):
        labels, verdicts = self.root / "labels", self.root / "verdicts"
        write_atomic(labels, [{"id": i, "label": label} for i, label in enumerate(
            ["same", "corrupt", "other_true", "same", "same"])])
        write_atomic(verdicts, [{"id": i, "verdict": verdict, "discrepancy": ""}
                                for i, verdict in [(0, "different"), (1, "same"), (2, "unsure"),
                                                   (3, "same"), (5, "same")]])
        with verdicts.open("a") as sink:
            sink.write("invalid json\n")
        result = calibrate(verdicts, labels)
        self.assertEqual(result["verdicts"], {
            "received": 6, "accepted": 4, "discarded": 2,
            "reasons": {"invalid_json": 1, "missing_label": 1},
        })
        self.assertEqual(result["labels"]["reasons"], {"missing_verdict": 1})
        for metric, expected in [("missed_corruption", 0.5), ("false_rejection", 0.5),
                                 ("unsure", 0.25)]:
            self.assertEqual(result[metric]["rate"], expected)
        self.assertAlmostEqual(result["missed_corruption"]["wilson_95"][1], 0.9054688)
        self.assertIsNone(result["passed"])

    def test_calibration_thresholds_use_the_upper_bounds(self):
        labels, verdicts = self.root / "labels", self.root / "verdicts"
        rows = [{"id": i, "label": "same" if i < 20 else "corrupt"} for i in range(60)]
        for sample, expected in [(rows, True), ([*rows[:20], rows[-1]], False), (rows[:20], None)]:
            write_atomic(labels, sample)
            write_atomic(verdicts, [{"id": row["id"], "discrepancy": "",
                                     "verdict": "same" if row["label"] == "same" else "different"}
                                    for row in sample])
            self.assertIs(calibrate(verdicts, labels)["passed"], expected)
        self.assertEqual(rate(0, 0), {"events": 0, "total": 0, "rate": None, "wilson_95": None})


if __name__ == "__main__":
    unittest.main()
