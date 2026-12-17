import ast
import contextlib
import io
import json
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import build
import evaluate


class Tokenizer(build.PlainMessages):
    def __call__(self, text, **kwargs):
        return {"input_ids": text.split()}

    def decode(self, tokens, **kwargs):
        return "theorem my_favorite_theorem : True := by trivial"


class P39Test(unittest.TestCase):
    def setUp(self):
        self.full = Path("kaggle_full/kernel_script.py")
        self.probe = Path("kaggle_probe/kernel_script.py")
        self.kernel = runpy.run_path(str(self.full))
        self.data = self.kernel["P39_INPUTS"]

    def test_context_and_generation_match(self):
        code, p31 = build.p31_inputs()
        self.assertTrue(self.full.read_text().startswith(code + "\n\n"))
        self.assertTrue(self.probe.read_text().startswith(code + "\n\n"))
        self.assertEqual(self.data["meta"]["generation_params"], p31["meta"]["generation_params"])
        self.assertEqual(self.kernel["PREFILL_CHUNK"], 1024)
        seeds = {(r["task_id"], r["attempt"]): p31["meta"]["seeds"][r["id"]] for r in p31["prompts"]}
        rows = self.data["prompts"]
        self.assertEqual(len(rows), 160)
        self.assertEqual({(r["task_id"], r["attempt"], r["arm"]) for r in rows},
                         {(task, attempt, arm) for task, attempt in seeds for arm in build.MODES})
        for row in rows:
            self.assertEqual(self.data["meta"]["seeds"][row["id"]], seeds[row["task_id"], row["attempt"]])
        contexts = build.p11.read_json(build.HERE / "context.json")
        self.assertEqual(self.data["contexts"], contexts)
        for i, raw in enumerate(build.p11.read_json(build.HERE.parent / "p15/dev.json"), 1):
            task = f"d{i:02}"
            for arm in build.MODES:
                prompt = contexts[task][arm]
                target = build.p11.Task(task, raw["name"], raw["file"], prompt["docstring"], raw["original"])
                build.reject_target(target, prompt["context"])
                template = build.PlainMessages()
                self.assertLessEqual(len(build.build_prompt(template, prompt)) - len(build.build_prompt(
                    template, {**prompt, "context": []})), 12000)
        with self.assertRaisesRegex(ValueError, "target theorem"):
            build.reject_target(target, [{"name": "innocent", "type": f"Uses {target.name}", "docstring": ""}])

    def test_probe_gates_full_and_deadline_flushes(self):
        main = self.kernel["p39_main"]
        meta = build.p11.read_json(self.full.with_name("kernel-metadata.json"))
        self.assertEqual(meta["kernel_sources"], ["korol2000bc/p39-probe"])
        clock = [0]
        calls = []
        tokenizer = Tokenizer()

        def fake_generate(model, tok, rows, params):
            calls.append(rows[0]["id"])
            self.assertEqual(params["max_time"], 14400)
            if len(calls) == 3:
                clock[0] += 14400
            return [len(build.build_prompt(tok, rows[0]["prompt"]).split())], [[1, 2]]

        def fake_load(meta):
            meta["accelerators"] = ["stub", "stub"]
            return SimpleNamespace(generation_config=SimpleNamespace(eos_token_id=2)), tokenizer

        torch = SimpleNamespace(cuda=SimpleNamespace(OutOfMemoryError=MemoryError),
                                inference_mode=contextlib.nullcontext)
        with TemporaryDirectory(dir=build.HERE) as temp, contextlib.redirect_stdout(io.StringIO()):
            root = Path(temp)
            with patch.dict(sys.modules, {"torch": torch, "transformers": SimpleNamespace(set_seed=lambda seed: None)}):
                with patch.dict(main.__globals__, {"load_model": fake_load, "generate_batch": fake_generate,
                                                   "perf_counter": lambda: clock[0]}):
                    with self.assertRaisesRegex(RuntimeError, "successful"):
                        main(self.data, "full", self.full, root / "full", root)
                    main(self.data, "probe", self.probe, root / "probe")
                    sizes = build.p11.read_json(root / "probe/prompt_sizes.json")
                    self.assertEqual((len(sizes["p31_gold50"]), len(sizes["p39"])), (20, 40))
                    self.assertEqual(set(calls), {row["id"] for row in
                                     self.kernel["longest_by_arm"](sizes["p39"]).values()})
                    different_code = root / "edited.py"
                    different_code.write_text("# edited\n" + self.full.read_text(), encoding="utf-8")
                    with self.assertRaisesRegex(RuntimeError, "successful"):
                        main(self.data, "full", different_code, root / "full", root)
                    main(self.data, "full", self.full, root / "full", root / "probe")
            answers = build.p11.read_jsonl(root / "full/answers.jsonl")
            summary = build.p11.read_json(root / "full/run_summary.json")
            self.assertEqual(len(answers), 1)
            self.assertEqual((summary["status"], summary["sent"], summary["received"], summary["unsent"]),
                             ("deadline", 1, 1, 159))

    def test_merge_and_report(self):
        p31 = build.p31_inputs()[1]["prompts"][0]
        p39 = self.data["prompts"][0]
        with TemporaryDirectory(dir=build.HERE) as temp, contextlib.redirect_stdout(io.StringIO()):
            root = Path(temp)
            for name, row in (("p31", p31), ("p39", p39)):
                path = root / f"{name}.jsonl"
                path.write_text(json.dumps({k: row[k] for k in ("id", "prompt_id")} |
                                           {"lean_type": "True", "output_tokens": 4}) + "\n")
            evaluate.prepare(root / "p39.jsonl", root, root / "p31.jsonl")
            strict = build.p11.read_json(root / "strict_batch.json")
            lean = build.p11.read_json(root / "lean_batch.json")
            self.assertEqual({r["id"] for r in lean["rows"]}, {p31["id"], p39["id"]})
            script = ast.parse((root / "kaggle_p28/kernel_script.py").read_text())
            payload = json.loads(ast.literal_eval(script.body[-1].body[0].value.args[0].args[0]))
            self.assertEqual(payload, strict)
            metadata = build.p11.read_json(root / "kaggle_p28/kernel-metadata.json")
            self.assertFalse(metadata["enable_gpu"])
            self.assertFalse(metadata["enable_internet"])
            strict_rows = [dict(id=r["id"], reason=None, verdict="эквивалентно", control_ok=True)
                           for r in strict["rows"]]
            strict_result = dict(batch_id=strict["batch_id"], physlib_commit=strict["physlib_commit"],
                                 results=strict_rows, failure=None,
                                 mutations={key: {"text": {"accepted": 10}} for key in "abc"})
            lean_result = dict(batch_id=lean["batch_id"], results=[
                dict(id=r["id"], accepted=True, errors=[], reference_ok=True,
                     forward=True, backward=True, equivalent=True) for r in lean["rows"]])
            build.p11.publish_json(root / "p28.json", strict_result)
            build.p11.publish_json(root / "lean.json", lean_result)
            table = evaluate.report(root, root / "lean.json", root / "p28.json")
            self.assertEqual(len(table), 7)
            self.assertEqual(sum(r["sent"] for r in table.values()), 2)
            self.assertTrue(all(r["accepted"]["ci95"] is None for r in table.values() if not r["sent"]))
            for arm in (p31["arm"], p39["arm"]):
                self.assertEqual((table[arm]["accepted"]["count"], table[arm]["strict_equivalent"]["count"]),
                                 (1, 1))
                self.assertEqual(table[arm]["strict_equivalent"]["ci95"], [1, 1])


if __name__ == "__main__":
    unittest.main()
