import ast
import base64
from contextlib import nullcontext
import json
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

import lean_batch
import p11
from stepfun import kernel_template


# Diagnostic excerpts from LAS, with the original indentation when logged.
UNKNOWN = "5:2: error(lean.unknownIdentifier): Unknown identifier `limUnder`"
MISMATCH = """n:5:59: error: Application type mismatch: The argument
  (H1, H2)
has type
  TwoHiggsDoublet × TwoHiggsDoublet
but is expected to have type
  TwoHiggsDoublet
in the application
  potential P (H1, H2)"""
OTHER = """cand_D01_stable_bad_name.lean:4:62: error: Function expected at
  PotentialIsStableXYZ
but this term has type
  ?m.1"""


class RetrievalTests(unittest.TestCase):
    def test_diagnostics_from_las(self):
        self.assertEqual(p11.parse_error(UNKNOWN), ("unknown_identifier", ["limUnder"]))
        category, names = p11.parse_error(MISMATCH)
        self.assertEqual(category, "type_mismatch")
        self.assertEqual(names[0], "potential")
        self.assertIn("TwoHiggsDoublet", names)
        category, names = p11.parse_error(OTHER)
        self.assertEqual(category, "other")
        self.assertIn("PotentialIsStableXYZ", names)

    def test_exclusions_and_deterministic_recovery_limit(self):
        task = p11.Task("d01", "Ns.target", "Source.lean", "original documentation", "True")
        rows = [
            {"name": task.name, "type": "False"},
            {"name": "Alias", "docstring": "Extra ORIGINAL  documentation!", "type": "False"},
            {"name": "SameType", "type": " True "},
            {"name": "MentionsTarget", "type": "P Ns.target"},
        ] + [{"name": f"Ns{i}.limUnder", "type": "False"} for i in range(20)]
        corpus = p11.Corpus(rows, [task])
        self.assertEqual(len(corpus.entries), 20)
        first = corpus.bm25(task.docstring)
        second = corpus.by_error(["limUnder", "limUnder"], first, "Ns19")
        self.assertEqual(second[0], "Ns19.limUnder")
        self.assertEqual(len(first), 10)
        self.assertEqual(len(second), 10)
        self.assertFalse(set(first).intersection(second))


class ExperimentTests(unittest.TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory(dir=p11.HERE)
        self.addCleanup(self.temp.cleanup)
        self.out = Path(self.temp.name)
        self.task = p11.Task("d01", "Ns.hidden", "Source.lean", "quartic potential", "True")
        rows = [{"name": f"Physics.term{i}", "type": "quartic potential"} for i in range(10)]
        rows += [{"name": "Unknown.example", "type": "Nat → Nat"},
                 {"name": "False.missing", "type": "Nat → Nat"}]
        self.corpus = p11.Corpus(rows, [self.task])

    def experiment(self, translator, checker):
        return p11.experiment([self.task], self.corpus, self.out, translator, checker, {})

    def rows(self, round_):
        return [json.loads(line) for line in (self.out / f"round-{round_}" / "prompts.jsonl")
                .read_text(encoding="utf-8").splitlines()]

    def test_full_stub_comparison(self):
        class StubWithUsage(p11.StubTranslator):
            def translate(self, prompts, folder):
                answered = super().translate(prompts, folder)
                for prompt, answer in zip(prompts, answered):
                    answer.update(input_tokens=100, output_tokens=10)
                    if prompt["arm"] == "C" and prompt["round"] == 2:
                        names = {row["name"] for row in prompt["prompt"]["context"]}
                        answer["lean_type"] = "True" if "Unknown.example" in names else "False.missing"
                return answered

        self.experiment(StubWithUsage(), p11.StubChecker())
        report = p11.read_json(self.out / "report.json")
        self.assertEqual({arm: data["calls"] for arm, data in report["arms"].items()},
                         {"A": 3, "B": 3, "C": 2})
        self.assertEqual({arm: data["equivalent_tasks"] for arm, data in report["arms"].items()},
                         {"A": 1, "B": 1, "C": 1})
        self.assertEqual(report["arms"]["C"]["input_tokens"]["total"], 200)
        self.assertEqual(report["actual_calls"], 6)
        self.assertEqual(report["actual_calls_by_round"], {"1": 3, "2": 2, "3": 1})
        self.assertEqual({row["arm"]: row["reused_from"] for row in report["attempts"]
                          if "reused_from" in row}, {"B": "A-d01-r1-a1", "C": "A-d01-r1-a1"})
        self.assertEqual(report["arms"]["C"]["rounds"][1]["equivalent_tasks"], 1)
        self.assertEqual(sum(row["accepted"] for row in report["attempts"] if row["arm"] == "A"), 2)
        self.assertEqual(len({p11.json_text(row["prompt"]) for row in self.rows(1)}), 1)
        retry = {row["arm"]: row["prompt"] for row in self.rows(2)}
        self.assertEqual(retry["B"]["lean_errors"], retry["C"]["lean_errors"])
        self.assertEqual(retry["C"]["previous_attempt"], "Unknown.example")
        self.assertEqual(len(retry["B"]["context"]), 10)
        self.assertEqual(len(retry["C"]["context"]), 11)
        self.assertEqual([row["arm"] for row in self.rows(3)], ["B"])
        self.assertIn("complete", self.experiment(StubWithUsage(), p11.StubChecker()))

    def test_file_round_resumes_and_binds_package_and_result(self):
        translator, checker = p11.FileTranslator(), p11.KaggleChecker("owner/p11-test")
        self.assertIn("waiting for 5 answer", self.experiment(translator, checker))
        folder = self.out / "round-1"
        answers = p11.StubTranslator().translate(self.rows(1), folder)
        answer_file = folder / "answers.jsonl"
        answer_file.write_text(p11.json_text(answers[0]) + "\n", encoding="utf-8")
        self.assertIn("waiting for 2 answer", self.experiment(translator, checker))
        self.assertFalse((folder / "kaggle").exists())
        answer_file.write_text("".join(p11.json_text(a) + "\n" for a in answers), encoding="utf-8")
        self.assertIn("waiting for Lean results", self.experiment(translator, checker))
        package = folder / "kaggle"
        script = package / "kernel_script.py"
        compile(script.read_text(encoding="utf-8"), str(script), "exec")
        metadata = p11.read_json(package / "kernel-metadata.json")
        self.assertEqual(metadata["id"], "owner/p11-test-r1")
        self.assertFalse(metadata["enable_internet"])
        batch = p11.read_json(folder / "batch.json")
        result = p11.StubChecker().check(batch, folder)
        (folder / "results.json").write_text(p11.json_text({**result, "batch_id": "stale"}))
        with self.assertRaisesRegex(ValueError, "batch_id"):
            self.experiment(translator, checker)
        (folder / "results.json").write_text(p11.json_text(result))
        self.assertIn("waiting for 2 answer", self.experiment(translator, checker))
        self.assertTrue((self.out / "round-2" / "prompts.jsonl").exists())

    def test_stepfun_generates_only_three_sequences_and_writes_five_answers(self):
        self.experiment(p11.FileTranslator(), p11.StubChecker())
        prompts = self.rows(1)
        model = SimpleNamespace(generation_config=SimpleNamespace(eos_token_id=0))
        tokenizer = SimpleNamespace(decode=lambda ids, **kwargs:
                                    f"theorem my_favorite_theorem : {ids[0]} = {ids[0]} := rfl")
        generator = Mock(return_value=([10] * 3, [[1, 0], [2, 0], [3, 0]]))
        inputs = {"prompts": prompts, "meta": {"generation_params": {"max_new_tokens": 100},
                                               "seeds": {"A-d01-r1-a1": 42}}}
        with (
            patch.object(kernel_template, "load_model", return_value=(model, tokenizer)),
            patch.object(kernel_template, "generate_batch", generator),
            patch.dict(sys.modules, {"torch": SimpleNamespace(inference_mode=nullcontext),
                                     "transformers": SimpleNamespace(set_seed=Mock())}),
        ):
            kernel_template.run(inputs, self.out)
        self.assertEqual([p["id"] for p in generator.call_args.args[2]],
                         [p["id"] for p in prompts[:3]])
        for file in ("answers.jsonl", "raw_outputs.jsonl"):
            rows = p11.by_id(p11.read_jsonl(self.out / file), {p["id"]: p for p in prompts}, "answer")
            self.assertEqual(len(rows), 5)
            for prompt in prompts[3:]:
                copy = rows[prompt["id"]]
                source = rows[copy["reused_from"]]
                self.assertEqual(copy["prompt_id"], prompt["prompt_id"])
                field = "lean_type" if file == "answers.jsonl" else "raw_output"
                self.assertEqual(copy[field], source[field])
        self.assertEqual(p11.read_json(self.out / "meta.json")["actual_calls"], 3)

    def test_lean_probe_packages_only_supplied_answers(self):
        translator = p11.FileTranslator()
        self.experiment(translator, p11.StubChecker())
        folder = self.out / "round-1"
        answer_file = self.out / "answers.jsonl"
        a = self.rows(1)[0]
        answer_file.write_text(p11.json_text({"id": a["id"], "prompt_id": a["prompt_id"],
                                            "lean_type": "True"}) + "\n", encoding="utf-8")
        out = self.out / "lean-probe"
        batch = p11.build_lean_probe(folder, answer_file, out, [self.task])
        metadata = p11.read_json(out / "kernel-metadata.json")
        self.assertEqual((metadata["id"], metadata["title"]),
                         ("[kaggle-user-3]/p11-lean-probe", "P11 Lean Probe"))
        self.assertEqual(metadata["kernel_sources"], ["[kaggle-user-3]/lean-cache-build"])
        self.assertFalse(metadata["enable_gpu"])
        self.assertFalse(metadata["enable_tpu"])
        self.assertFalse(metadata["enable_internet"])
        runner = ast.parse((out / "kernel_script.py").read_text(encoding="utf-8"))
        payload = runner.body[-1].body[0].value.args[0].value
        data = json.loads(base64.b64decode(payload))
        self.assertEqual(data["batch"], batch)
        self.assertEqual([row["id"] for row in batch["rows"]], [a["id"]])
        self.assertTrue(p11.StubChecker().check(data["batch"], out)["results"][0]["equivalent"])

    def test_reuse_requires_same_task_prompt_and_first_round(self):
        self.experiment(p11.FileTranslator(), p11.StubChecker())
        a1, a2, a3, b, c = self.rows(1)
        b = {**b, "prompt": {**b["prompt"], "context": []}}
        later = {**c, "id": "C-d01-r2-a1", "round": 2}
        other = {**c, "id": "C-d02-r1-a1", "task_id": "d02"}
        groups = kernel_template.translation_groups([a1, a2, a3, b, c, later, other])
        self.assertEqual(groups, [[a1, c], [a2], [a3], [b], [later], [other]])


LEAN = os.environ.get("P11_TEST_LEAN") or shutil.which("lean")


@unittest.skipUnless(LEAN, "set P11_TEST_LEAN to a local Lean 4.35 binary")
class LeanBatchTests(unittest.TestCase):
    def test_one_native_invocation_for_mixed_candidates(self):
        with TemporaryDirectory(dir=p11.HERE) as temp:
            project = Path(temp)
            # Use a fixture with only Lean itself; no network or Mathlib cache needed.
            (project / "Source.lean").write_text("open Nat\n", encoding="utf-8")
            original = "∀ n : Nat, n ≤ n"
            rows = [
                ("equiv", "∀ n : Nat,\n  n ≤ n", original),
                ("different", "False", original),
                ("unknown", "unknownP11", original),
                ("mismatch", "Nat.succ true = 0", original),
                ("sort", "Nat", original),
                ("injection", "True\n#exit", original),
                ("sorry", "True ∧ (by sorry)", original),
                ("bad_reference", "True", "Unknown.reference"),
            ]
            batch = {"batch_id": "fixture", "rows": [
                {"id": key, "name": "Nat.le_refl", "file": "Source.lean", "lean_type": candidate,
                 "original": reference} for key, candidate, reference in rows
            ]}
            result = lean_batch.run_batch(batch, project, project,
                                          (p11.HERE / "batch_prelude.lean").read_text(),
                                          command=(str(Path(LEAN).resolve()),), import_module="Lean")
            outcomes = {r["id"]: r for r in result["results"]}
            self.assertTrue(outcomes["equiv"]["equivalent"])
            self.assertTrue(outcomes["different"]["accepted"])
            self.assertFalse(outcomes["different"]["equivalent"])
            for key in ("unknown", "mismatch", "sort", "injection", "sorry"):
                self.assertFalse(outcomes[key]["accepted"], key)
            self.assertIn("unknownP11", outcomes["unknown"]["errors"][0])
            self.assertIn("end of input", outcomes["injection"]["errors"][0])
            self.assertTrue(outcomes["bad_reference"]["accepted"])
            self.assertFalse(outcomes["bad_reference"]["reference_ok"])
            self.assertIsNone(outcomes["bad_reference"]["equivalent"])


if __name__ == "__main__":
    unittest.main()
