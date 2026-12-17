import contextlib
import gzip
import io
import json
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from calibrate import calibrate
from judge import CHECKS, description_reason, main, valid_comparison
from jsonl import HERE, write_atomic


class P44Tests(unittest.TestCase):
    def test_description(self):
        self.assertEqual(description_reason(None), "missing_description")
        self.assertEqual(description_reason("Note that the LHS is the expression used within"),
                         "reference_or_comment")
        self.assertEqual(description_reason("Useful implementation detail for digits"),
                         "no_explicit_claim")
        self.assertIsNone(description_reason("Every integer is at most its square."))

    def test_verdict_contract(self):
        checks = {key: {"status": "match", "detail": ""} for key in CHECKS}
        self.assertTrue(valid_comparison(dict(verdict="same", discrepancy="", checks=checks)))
        checks["constants"] = {"status": "mismatch", "detail": "Description has 2, Lean has 3."}
        self.assertFalse(valid_comparison(dict(verdict="same", discrepancy="", checks=checks)))
        self.assertTrue(valid_comparison(dict(verdict="different", discrepancy="2 vs 3", checks=checks)))
        checks["constants"]["detail"] = ""
        self.assertFalse(valid_comparison(dict(verdict="different", discrepancy="2 vs 3", checks=checks)))
        self.assertFalse(valid_comparison(dict(verdict="different", discrepancy="2 vs 3", checks={})))

    def test_cli_with_subprocess_stub(self):
        with TemporaryDirectory(dir=HERE) as scratch:
            path = Path(scratch)
            base = dict(name="PrivateReference", namespace="", file="test", label="corrupt",
                        lean_type="∀ (x : Nat), x < 2")
            controls, verdicts, cache = (path / part for part in ("in.jsonl", "out.jsonl", "cache"))
            write_atomic(controls, [dict(base, id=1, docstring="Every number is at most two."),
                                    dict(base, id=2, docstring=None)])
            stub = path / "stub.py"
            checks = {key: {"status": "not_applicable", "detail": ""} for key in CHECKS}
            checks["inequality_strictness"] = {"status": "unclear", "detail": "Stub uncertainty"}
            result = dict(verdict="unsure", discrepancy="Stub declines to guess.", checks=checks)
            stub.write_text(f"""
import json, sys
from pathlib import Path
prompt = sys.stdin.read()
fields = json.loads(prompt.split("\\n\\n", 1)[1])
assert set(fields) in ({{"lean_type", "declarations"}},
                       {{"lean_type", "description", "restatement"}})
assert "PrivateReference" not in prompt
answer = {{"restatement": "Every natural number is strictly below two."}}
if "description" in fields:
    assert all(key in prompt for key in {CHECKS!r})
    answer = {result!r}
Path(sys.argv[1]).write_text(json.dumps(answer))
""")
            corpus = path / "corpus.gz"
            with gzip.open(corpus, "wt"):
                pass
            stderr = io.StringIO()
            with contextlib.redirect_stderr(stderr):
                self.assertEqual(main([str(controls), "--corpus", str(corpus),
                                       "--command", f"{sys.executable} {stub} {{output}}",
                                       "--out", str(verdicts), "--cache", str(cache)]), 0)
            rows = [json.loads(line) for line in verdicts.read_text().splitlines()]
            self.assertEqual(rows, [dict(id=1, **result),
                                    dict(id=2, verdict="unsure", reason="missing_description",
                                         discrepancy="Description did not pass the informativeness filter.")])
            self.assertEqual(json.loads(stderr.getvalue())["prefiltered_unsure"],
                             {"missing_description": 1})
            self.assertEqual(len(list(cache.rglob("*.json"))), 2)

    def test_r13(self):
        with TemporaryDirectory(dir=HERE) as scratch:
            labels, verdicts = (Path(scratch) / part for part in ("labels", "verdicts"))
            expected = ["corrupt"] * 40 + ["same"] * 30 + ["other_true"]
            actual = ["different"] * 39 + ["unsure"] + ["same"] * 31
            write_atomic(labels, (dict(id=i, label=label) for i, label in enumerate(expected)))
            write_atomic(verdicts, (dict(id=i, verdict=value, discrepancy="")
                                    for i, value in enumerate(actual)))
            result = calibrate(verdicts, labels)
            self.assertTrue(result["passed"])
            self.assertEqual(result["missed_corruption"]["total"], 40)
            self.assertEqual(result["false_rejection"]["total"], 30)
            self.assertEqual(result["other_true_called_same"]["events"], 1)
            self.assertEqual(result["unsure"]["events"], 1)
            actual[0] = "same"
            write_atomic(verdicts, (dict(id=i, verdict=value, discrepancy="")
                                    for i, value in enumerate(actual)))
            self.assertFalse(calibrate(verdicts, labels)["passed"])


if __name__ == "__main__":
    unittest.main()
