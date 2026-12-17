import json
import unittest

from equiv import DONE, parse_output
from report import summarize


class ParseTests(unittest.TestCase):
    rows = [{"name": "Fixture.result", "mutation": "fixture"}]
    locations = {
        2: (0, "reference"), 3: (0, "control"), 4: (0, "mutant"),
        6: (0, "control.forward"), 8: (0, "control.backward"),
        10: (0, "mutant.forward"), 12: (0, "mutant.backward"),
    }
    proofs = {
        (0, "control.forward"): "p15_cf", (0, "control.backward"): "p15_cb",
        (0, "mutant.forward"): "p15_mf", (0, "mutant.backward"): "p15_mb",
    }
    sentinel = 14

    def msg(self, line, severity, data):
        return json.dumps({"pos": {"line": line}, "severity": severity, "data": data})

    def audit(self, line, axiom=None):
        name = self.proofs[self.locations[line]]
        result = f"depends on axioms: [{axiom}]" if axiom else "does not depend on any axioms"
        return self.msg(line, "information", f"'Fixture.{name}' {result}")

    def parse(self, messages, code=0, complete=True):
        if complete:
            messages = [*messages, self.msg(self.sentinel, "information", DONE)]
        return parse_output("\n".join(["ordinary stdout", *messages]), code,
                            self.locations, self.proofs, self.sentinel, self.rows)

    def test_bidirectional_and_report(self):
        results = self.parse([
            self.audit(6), self.audit(8, "propext"), self.audit(10),
            self.msg(12, "error", "tactic failed"),
            self.msg(3, "information", "P15_PERMUTED"),
            self.msg(3, "information", "P15_RENAMED"),
        ], 1)
        self.assertTrue(results[0]["accepted"])
        self.assertTrue(results[0]["permuted"])
        self.assertTrue(results[0]["renamed"])
        self.assertTrue(results[1]["forward"])
        self.assertFalse(results[1]["backward"])
        summary = summarize({"profile": "stub", "max_heartbeats": 99, "results": results},
                            {"Fixture.result"})
        self.assertEqual((summary["true_accepted"], summary["false_accepted"]), (1, 0))
        results = self.parse([self.audit(line) for line in (6, 8, 10, 12)])
        self.assertTrue(results[1]["accepted"])

    def test_reject_direct_and_transitive_sorry(self):
        results = self.parse([
            self.audit(6), self.audit(8),
            self.msg(8, "warning", "declaration uses `sorry`"),
            self.audit(10, "propext, sorryAx"), self.audit(12),
        ])
        self.assertFalse(results[0]["accepted"])
        self.assertFalse(results[1]["accepted"])

    def test_invalid_candidate_is_unchecked(self):
        results = self.parse([self.audit(6), self.audit(8), self.msg(4, "error", "bad term")], 1)
        self.assertFalse(results[1]["accepted"])
        self.assertIsNone(results[1]["forward"])
        self.assertIsNone(results[1]["backward"])
        self.assertEqual(results[1]["candidate_errors"], ["bad term"])

    def test_bad_reference_invalidates_both_cases(self):
        results = self.parse([self.msg(2, "error", "unknown declaration")], 1)
        self.assertTrue(all(row["forward"] is None and not row["accepted"] for row in results))

    def test_missing_completion_or_audit_is_fatal(self):
        with self.assertRaisesRegex(RuntimeError, "did not complete"):
            self.parse([], complete=False)
        with self.assertRaisesRegex(RuntimeError, "did not complete"):
            self.parse([], code=137)
        with self.assertRaisesRegex(RuntimeError, "Missing Lean axiom audit"):
            self.parse([])

    def test_unattributed_error_is_fatal(self):
        with self.assertRaisesRegex(RuntimeError, "outside a check"):
            self.parse([self.msg(1, "error", "bad import")], 1)


if __name__ == "__main__":
    unittest.main()
