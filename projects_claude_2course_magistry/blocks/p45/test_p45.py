import gzip
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from build import HERE, PromptText, p11, write_json
from context import BODY_LIMIT, audit, enrich
from runtime import enrich_template
from stepfun import kernel_template


class P45Test(unittest.TestCase):
    def test_context_and_leakage_rules(self):
        with tempfile.TemporaryDirectory(dir=HERE) as temp:
            root = Path(temp)
            (root / "Physlib").mkdir()
            source = """namespace N
open Outer
section Room
open Closed
end Room
/- open Hidden /- " -/ open AlsoHidden -/
open Inline in
def adjacent := 42
/-- Target private doc. -/
open Local in
lemma target : longUniqueClaim = otherLongClaim := by
  exact targetPrivateProof
/-- No borrowing this, either. -/
def sibling := 19
end N
"""
            (root / "Physlib/Main.lean").write_text(source, encoding="utf-8")
            (root / "Physlib/Defs.lean").write_text(
                'def physical :=\n  "' + "x" * BODY_LIMIT + '"\ndef next := 0\n',
                encoding="utf-8")
            main, defs = "Physlib/Main.lean", "Physlib/Defs.lean"
            task = p11.Task("d01", "N.target", main, "Target private doc.",
                            "longUniqueClaim=otherLongClaim")
            frozen = {"d01": {"gold": {"docstring": task.docstring, "context": [
                {"name": "physical", "type": "String", "docstring": ""},
                {"name": "absent", "type": "Nat", "docstring": ""},
            ]}}}

            def row(name, typ, file=defs, line=1, deps=(), theorem=True, doc=None):
                return dict(name=name, type=typ, file=file, line=line, type_deps=deps,
                            is_theorem=theorem, docstring=doc, module=file)

            rows = [
                row(task.name, task.original, main, 9, doc=task.docstring),
                row("physical", "String", theorem=False),
                row("absent", "Nat", line=None, theorem=False),
                row("a", "A", main, deps=["physical"]),
                row("b", "longUniqueClaim  = otherLongClaim", deps=["physical"]),
                row("c", "N.target", deps=["physical"]),
                row("d", "exact targetPrivateProof", deps=["physical"]),
                row("e", "Target private doc.", deps=["physical"]),
                row("f", "physical = physical", deps=["physical"]),
            ]
            path = root / "decls.jsonl.gz"
            with gzip.open(path, "wt", encoding="utf-8") as stream:
                for entry in rows:
                    stream.write(json.dumps(entry) + "\n")
            contexts, guard, stats = enrich([task], frozen, path, root)

        arms = contexts["d01"]
        self.assertEqual(arms["header"]["context"], [])
        self.assertEqual(arms["header"]["header"], ["namespace N", "open Outer", "open Local in"])
        self.assertEqual(arms["gold_header"]["context"], frozen["d01"]["gold"]["context"])
        self.assertEqual(stats, {"physical_entries": 2, "bodies_truncated": 1,
                                 "bodies_missing": 1, "usages_missing": 1})
        body = arms["gold_body"]["context"][0]["body"]
        self.assertEqual(len(body), BODY_LIMIT)
        self.assertEqual(arms["gold_usage"]["context"][0]["usage"], "f : physical = physical")

        def render(prompt):
            return "\n".join([prompt.get("docstring", ""), *prompt.get("header", ()),
                              *prompt.get("context", ())])

        safe = {"d01": {"header": arms["header"]}}
        self.assertEqual(audit(safe, guard, render), [])
        for forbidden in (source.split("/-- Target")[1].split("/-- No")[0],
                          task.name, task.original, task.docstring, "exact targetPrivateProof"):
            with self.subTest(forbidden=forbidden):
                self.assertEqual(audit({"d01": {"bad": {"context": [forbidden]}}}, guard, render),
                                 [("d01", "bad")])
        for forbidden in ("def sibling := 19", "open A in theorem injected"):
            self.assertEqual(audit({"d01": {"bad": {"header": [forbidden]}}}, guard, render),
                             [("d01", "bad")])

    def test_prompt_preserves_gold_format(self):
        namespace = {}
        template = Path(kernel_template.__file__).read_text(encoding="utf-8")
        exec(enrich_template(template), namespace)
        entry = {"name": "N.value", "type": "Nat", "docstring": "A fixed value"}
        prompt = {"docstring": "A claim", "context": [entry]}
        tokenizer = PromptText()
        render = namespace["build_prompt"]
        old = kernel_template.build_prompt(tokenizer, prompt)
        self.assertEqual(render(tokenizer, prompt), old)
        new = render(tokenizer, {**prompt, "header": ["namespace N", "open Tools"], "context": [
            {**entry, "body": "def value := 1", "usage": "ctx : N.value = 1"},
        ]})
        for text in ("namespace N", "open Tools", "fully qualified names", "def value := 1",
                     "ctx : N.value = 1"):
            self.assertIn(text, new)
        self.assertNotIn("Definitions and notation", render(tokenizer, {**prompt, "context": []}))

    def test_cpu_packages_and_report(self):
        import evaluate

        with tempfile.TemporaryDirectory(dir=HERE) as temp:
            root = Path(temp)
            out = root / "out"
            answer_dir = root / "header"
            answer_dir.mkdir()
            key = "p45-d01-header-a1"
            row = dict(id=key, prompt_id="stub", task_id="d01", round=1, arm="header", attempt=1)
            write_json(root / "design.json", {"prompts": [row], "physlib_commit": p11.PHYS_REV})
            answer = dict(id=key, prompt_id="stub", lean_type="True", input_tokens=8, output_tokens=1)
            (answer_dir / "answers.jsonl").write_text(json.dumps(answer) + "\n", encoding="utf-8")
            task = p11.Task("d01", "Stub.target", "Physlib/Stub.lean", "A claim", "True")
            with patch.object(evaluate, "SHARDS", root), patch.object(evaluate, "dev_tasks", return_value=[task]):
                evaluate.prepare(root, out)
            lean = p11.read_json(out / "lean_batch.json")
            strict = p11.read_json(out / "strict_batch.json")
            self.assertEqual([row["id"] for row in lean["rows"]], [key])
            self.assertGreater(len(strict["rows"]), 1)
            self.assertEqual(strict["rows"][-1]["id"], key)
            for check in ("lean", "strict"):
                package = out / f"kaggle_{check}"
                compile((package / "kernel_script.py").read_text(), str(package), "exec")
                self.assertEqual(p11.read_json(package / "kernel-metadata.json")["id"],
                                 f"OWNER/p45-eval-{check}")
            write_json(root / "lean.json", {"batch_id": lean["batch_id"], "results": [
                dict(id=key, accepted=True, errors=[], reference_ok=True,
                     forward=True, backward=True, equivalent=True),
            ]})
            write_json(root / "strict.json", {**strict, "failure": None, "results": [
                {"id": r["id"], "verdict": "эквивалентно" if r["id"] == key else "не установлено"}
                for r in strict["rows"]
            ]})
            table = evaluate.report(out, root / "lean.json", root / "strict.json")
            self.assertEqual(table["header"]["accepted"], 1)
            self.assertEqual(table["header"]["strict_equivalent"], 1)
            self.assertEqual(table["gold"]["sent"], 80)


if __name__ == "__main__":
    unittest.main()
