import json
import re
import unittest
from pathlib import Path

from stepfun.kernel_template import extract_type


LAS_OUTPUT = Path(
    "/home/[user]/claude_2course_magistry/thesis/agent_formalized_tasks/"
    "las_v2/e2/candidates_stepfun.json"
)


class ExtractTypeTest(unittest.TestCase):
    @unittest.skipUnless(LAS_OUTPUT.is_file(), "Local LAS raw outputs are unavailable")
    def test_real_las_outputs(self):
        rows = json.loads(LAS_OUTPUT.read_text(encoding="utf-8"))
        self.assertTrue(rows)
        for row in rows:
            with self.subTest(step=row["step_id"]):
                binders, result = re.split(r"(?<=\))\s+:(?=\s)", row["lean_statement"], maxsplit=1)
                self.assertEqual(extract_type(row["raw_output"]), f"∀ {binders}, {result.strip()}")

    def test_implicit_instance_and_dependent_binders(self):
        raw = (
            "reasoning</think>```Lean4\n"
            "theorem my_favorite_theorem.{u} {α : Type u} [DecidableEq α] "
            "(x : α) (h : x = x) : h = h := rfl\n```"
        )
        self.assertEqual(extract_type(raw), "∀ {α : Type u} [DecidableEq α] (x : α) (h : x = x), h = h")

    def test_type_with_internal_assignment(self):
        raw = 'theorem my_favorite_theorem : let s := "σ := )"; s = s := by rfl'
        self.assertEqual(extract_type(raw), 'let s := "σ := )"; s = s')

    def test_escaped_output_and_no_proof(self):
        raw = 'reasoning</think>```Lean4\\ntheorem my_favorite_theorem : True\\n```'
        self.assertEqual(extract_type(raw), "True")

    def test_empty_on_incomplete_output(self):
        self.assertEqual(extract_type("<think>still working"), "")
        self.assertEqual(extract_type("</think>theorem my_favorite_theorem (x : Nat"), "")
        self.assertEqual(extract_type("</think>theorem my_favorite_theorem : ∀ x", truncated=True), "")
        tentative = "reasoning\n```lean4\ntheorem my_favorite_theorem : True := by sorry"
        self.assertEqual(extract_type(tentative, truncated=True), "")
