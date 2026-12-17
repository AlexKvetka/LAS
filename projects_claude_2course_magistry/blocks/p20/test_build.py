from pathlib import Path
import unittest
from unittest.mock import patch

from build import attempt, classify, collect, measure, report, source_step
from schema import validate


class BuildTests(unittest.TestCase):
    def setUp(self):
        self.row = {"id": "A-d01-r1-a1", "name": "Demo.lemma", "file": "Demo.lean",
                    "lean_type": "UnknownThing", "original": "Demo.needed"}
        self.step = source_step(self.row, "d01", "corpus#Demo.lemma", "translation")
        self.step.update(status="not_formalized", reason="Lean rejected")
        self.lean = {"id": self.row["id"], "accepted": False,
                     "errors": ["Unknown constant `UnknownThing`"]}
        self.strict = {"id": self.row["id"], "name": self.row["name"], "task_id": "d01", "arm": "A",
                       "verdict": "не установлено", "reason": "no_structural_proof"}
        self.attempt = attempt(self.step, self.row["id"], "answers#A-d01-r1-a1",
                               self.row["lean_type"], ["Demo.extra"], ["Demo.needed"],
                               self.lean["errors"], lean=self.lean)
        self.step["attempts"].append(self.attempt)

    def test_empty_links_stop_report(self):
        validate([self.step])
        for row, field in ((self.step, "source_id"), (self.attempt, "step_id"),
                           (self.attempt["lean"], "attempt_id"), (self.attempt["lean"], "evidence")):
            with self.subTest(field=field), patch.dict(row, {field: " "}):
                with self.assertRaises(ValueError):
                    report([self.step], [], {})
        with patch.dict(self.attempt, {"reused_from": "missing"}):
            with self.assertRaises(ValueError):
                validate([self.step])

    def test_bad_fields(self):
        with patch.dict(self.step, {"status": "accepted"}):
            with self.assertRaises(ValueError):
                validate([self.step])
        with patch.dict(self.attempt["usage"], {"input_tokens": True}):
            with self.assertRaises(ValueError):
                validate([self.step])

    def test_classification(self):
        for term, errors, expected in (
            ("", ["Unknown constant `x`"], "empty"),
            ("abc", ["Type mismatch", "Unknown identifier `x`"], "names"),
            ("abc", ["Application type mismatch"], "types"),
            ("abc", ["unexpected token"], "other"),
        ):
            with self.subTest(expected=expected), patch.dict(self.attempt, term=term, lean_errors=errors):
                self.assertEqual(classify(self.attempt), expected)

    def test_collect_and_report(self):
        rows = []
        for n, arm, accepted in ((1, "A", True), (2, "B", False), (3, "C", False)):
            key = f"{arm}-d01-r{n}-a1"
            prompt = {"task_id": "d01", "arm": arm, "round": n, "prompt_id": f"p{n}",
                      "prompt": {"context": [{"name": "Demo.needed"}] if n == 3 else []}}
            lean = dict(self.lean, id=key, accepted=accepted, errors=[] if accepted else self.lean["errors"])
            rows.append(("rev", [(dict(self.row, id=key), prompt, {}, lean)]))
        summary = {"batch_id": "batch", "physlib_commit": "rev", "failure": None,
                   "controls_pass": False, "results": [self.strict]}
        ref = dict(self.row, type=self.row["original"], type_deps=["Demo.needed", "Nat"])
        with patch("build.round_data", side_effect=rows), patch("build.read", side_effect=[summary, []]), \
                patch("build.references", return_value=({"Demo.needed"}, {ref["name"]: ref})):
            records, attempts, strict = collect(Path("p11"), Path("p28b"))
        self.assertEqual(records[0]["status"], "abstain")
        self.assertEqual([a["block"] for a in attempts], ["meaning", "names", "names"])
        self.assertIsNone(attempts[0]["judge"])
        self.assertEqual(measure(attempts)["unknown_with_gap"], 1)
        self.assertIn("| Все попытки | 1 | 2 | 50,0% |", report(records, attempts, strict))

    def test_strict_join_rejects_missing_verdict(self):
        prompt = {"task_id": "d01", "arm": "A", "round": 1}
        translation = (self.row, prompt, {}, dict(self.lean, accepted=True))
        summary = {"batch_id": "batch", "physlib_commit": "rev", "failure": None, "results": []}
        with patch("build.round_data", side_effect=[("rev", [translation]), ("rev", []), ("rev", [])]), \
                patch("build.read", side_effect=[summary, []]):
            with self.assertRaisesRegex(ValueError, "Unmatched strict"):
                collect(Path("p11"), Path("p28b"))


if __name__ == "__main__":
    unittest.main()
