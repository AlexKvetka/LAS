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

import evaluate
from build import ATTEMPTS, HERE, SHARDS, VARIANTS, load_contexts, p11, write_json


class StubTokenizer:
    def apply_chat_template(self, messages, **kwargs):
        return messages[1]["content"]

    def __call__(self, prompt, **kwargs):
        return {"input_ids": prompt.split()}

    def decode(self, tokens, **kwargs):
        return "" if tokens[0] == 0 else "theorem my_favorite_theorem : True := by trivial"


class FakeOOM(Exception):
    pass


class P31Test(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kernels = {arm: runpy.run_path(str(SHARDS / arm / "kernel_script.py")) for arm in VARIANTS}
        cls.tasks, _ = p11.read_dev(p11.PAIRS)

    def test_frozen_design_and_paired_seeds(self):
        context = p11.read_json(SHARDS / "context.json")
        legacy = p11.read_json(HERE / "context.json")
        pipeline = p11.read_json(HERE.parent / "p39/context.json")
        design = {r["id"]: r for r in p11.read_json(SHARDS / "design.json")["prompts"]}
        self.assertEqual(context, load_contexts(self.tasks, legacy, pipeline))
        self.assertEqual(len(design), 480)
        references = p11.Corpus([], self.tasks).reference_names
        seeds = {}
        expected = {(task.id, a) for task in self.tasks for a in range(1, ATTEMPTS + 1)}
        for arm, kernel in self.kernels.items():
            data = kernel["P31_INPUTS"]
            self.assertEqual(len(data["prompts"]), 80)
            self.assertEqual({(r["task_id"], r["attempt"]) for r in data["prompts"]}, expected)
            self.assertEqual(data["meta"]["generation_params"], {
                "do_sample": True, "temperature": .6, "top_p": .95, "top_k": 0,
                "max_new_tokens": 6144})
            slug = "p31-" + arm.replace("_", "-")
            metadata = p11.read_json(SHARDS / arm / "kernel-metadata.json")
            self.assertEqual((metadata["id"], metadata["title"]), (f"OWNER/{slug}", slug))
            self.assertTrue(metadata["enable_gpu"] and metadata["enable_internet"])
            self.assertFalse(metadata["kernel_sources"])
            for row in data["prompts"]:
                self.assertEqual(row["arm"], arm)
                self.assertEqual(row, design[row["id"]])
                task = row["task_id"]
                prompt = data["contexts"][task]
                self.assertEqual(prompt, context[task][arm])
                self.assertIsNone(references.search(kernel["build_prompt"](StubTokenizer(), prompt)))
                self.assertEqual(row["prompt_id"], p11.digest(
                    {**{k: v for k, v in row.items() if k != "prompt_id"}, "prompt": prompt}))
                key, seed = (task, row["attempt"]), data["meta"]["seeds"][row["id"]]
                self.assertEqual(seed, seeds.setdefault(key, seed))
        self.assertEqual(len(set(seeds.values())), 80)

    def test_probe_first_keeps_no_type_and_obeys_deadline(self):
        kernel = self.kernels["gold10"]
        data = kernel["P31_INPUTS"]
        main = kernel["run_shard"]
        tokenizer = StubTokenizer()
        model = SimpleNamespace(generation_config=SimpleNamespace(eos_token_id=9))
        clock, calls, seeds = [0], [], []

        def generate(model, tokenizer, rows, params):
            self.assertGreater(params["max_time"], 0)
            # The prior response must already be on disk when the next query starts.
            self.assertEqual(len(p11.read_jsonl(out / "answers.jsonl")), len(calls))
            clock[0] += 1
            row = rows[0]
            calls.append(row["id"])
            return [len(kernel["build_prompt"](tokenizer, row["prompt"]).split())], [[len(calls) - 1, 9]]

        modules = {"torch": SimpleNamespace(inference_mode=contextlib.nullcontext,
                                           cuda=SimpleNamespace(OutOfMemoryError=FakeOOM)),
                   "transformers": SimpleNamespace(set_seed=seeds.append)}
        overrides = {"load_model": lambda meta: (model, tokenizer), "generate_batch": generate,
                     "perf_counter": lambda: clock[0], "HOURS_8": 2}
        with (TemporaryDirectory(dir=HERE) as tmp, patch.dict(sys.modules, modules),
              patch.dict(main.__globals__, overrides), contextlib.redirect_stdout(io.StringIO()) as log):
            out = Path(tmp)
            main(data, out)
            rows = p11.read_jsonl(out / "answers.jsonl")
            longest = max(len(kernel["build_prompt"](tokenizer, p).split()) for p in data["contexts"].values())
            self.assertEqual(rows[0]["input_tokens"], longest)
            self.assertTrue(calls[0].endswith("-a1"))
            self.assertEqual(rows[0]["reason"], "no_lean_type")
            self.assertEqual(rows[1]["lean_type"], "True")
            self.assertEqual(seeds, [data["meta"]["seeds"][key] for key in calls])
            summary = p11.read_json(out / "run_summary.json")
            self.assertEqual((summary["received"], summary["discarded"], summary["unsent"], summary["status"]),
                             (2, 0, 78, "deadline"))
            self.assertIn("2/80", log.getvalue())

            def oom(*args):
                raise FakeOOM

            with patch.dict(main.__globals__, {"generate_batch": oom, "HOURS_8": 100}):
                with self.assertRaises(FakeOOM):
                    main(data, out)
            summary = p11.read_json(out / "run_summary.json")
            self.assertEqual((summary["sent"], summary["discarded"], summary["status"]), (1, 1, "error"))
            self.assertEqual(p11.read_jsonl(out / "answers.jsonl")[0]["reason"], "gpu_oom")

    def test_generate_filters_cache_implementation_and_chunks_prefill(self):
        class Tokens:
            shape = (1, 2051)

            def to(self, device):
                return self

            def __getitem__(self, key):
                return key[1]

        class Model:
            generation_config = SimpleNamespace(cache_implementation="dynamic")

            def get_input_embeddings(self):
                return SimpleNamespace(weight=SimpleNamespace(device="fake-gpu"))

            def __call__(self, **kwargs):
                chunks.append(kwargs["input_ids"])
                self.assert_cache(kwargs)

            def generate(self, **kwargs):
                self.assert_cache(kwargs)
                self_test.assertNotIn("cache_implementation", kwargs)
                self_test.assertIsNone(self.generation_config.cache_implementation)
                return Generated()

            def assert_cache(self, kwargs):
                self_test.assertIs(kwargs["past_key_values"], cache)

        class Generated:
            def __getitem__(self, key):
                self_test.assertEqual(key[1], slice(2051, None))
                return SimpleNamespace(tolist=lambda: [[42]])

        class Tokenizer(StubTokenizer):
            pad_token_id = 0

            def __call__(self, prompt, **kwargs):
                return {"input_ids": Tokens()}

        self_test, chunks, cache = self, [], object()
        modules = {"torch": SimpleNamespace(ones_like=lambda ids: ids),
                   "transformers": SimpleNamespace(DynamicCache=lambda: cache)}
        kernel = self.kernels["empty"]
        data = kernel["P31_INPUTS"]
        row = {**data["prompts"][0], "prompt": data["contexts"][data["prompts"][0]["task_id"]]}
        with patch.dict(sys.modules, modules):
            self.assertEqual(kernel["generate_batch"](Model(), Tokenizer(), [row],
                             {"max_new_tokens": 6144, "cache_implementation": "dynamic"}), ([2051], [[42]]))
        self.assertEqual(chunks, [slice(0, 1024), slice(1024, 2048), slice(2048, 2050)])

    def test_evaluation_merges_shards_and_pairs_attempts(self):
        design = p11.read_json(SHARDS / "design.json")["prompts"]
        with TemporaryDirectory(dir=HERE) as tmp, contextlib.redirect_stdout(io.StringIO()):
            root = Path(tmp)
            out = root / "out"
            for arm, folder, attempts, tokens in (("empty", "empty", (1, 2), 10),
                                                  ("pipe_bm25", "p31-pipe-bm25", (2, 3), 30)):
                directory = root / folder
                directory.mkdir()
                rows = [{**{k: row[k] for k in ("id", "prompt_id")}, "lean_type": "",
                         "input_tokens": tokens, "output_tokens": 5, "reason": "no_lean_type"}
                        for row in design if row["task_id"] == "d01" and row["arm"] == arm
                        and row["attempt"] in attempts]
                if arm == "pipe_bm25":
                    success = next(row for row in rows if row["id"].endswith("-a2"))
                    success["lean_type"] = "True"
                    del success["reason"]
                (directory / "answers.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
            evaluate.prepare(root, out)
            batch = p11.read_json(out / "lean_batch.json")
            self.assertEqual(len(batch["rows"]), 4)
            strict = p11.read_json(out / "strict_batch.json")
            expected_metadata = p11.read_json(HERE.parent / "p28b/kaggle/kernel-metadata.json")
            for kind in ("lean", "strict"):
                package = out / f"kaggle_{kind}"
                slug = f"p31-eval-{kind}"
                self.assertEqual(p11.read_json(package / "kernel-metadata.json"),
                                 {**expected_metadata, "id": f"[kaggle-user-3]/{slug}", "title": slug})
                self.assertTrue(callable(runpy.run_path(str(package / "kernel_script.py"))["kaggle_main"]))
            summary = {k: strict[k] for k in ("batch_id", "physlib_commit")}
            summary.update(failure=None, controls_pass=False)
            summary["results"] = [{"id": r["id"], "control_ok": True,
                                   "verdict": "эквивалентно" if r["id"] == success["id"] else "не установлено"}
                                  for r in strict["rows"]]
            negative = next(result for row, result in zip(strict["rows"], summary["results"])
                            if row.get("label") == "corrupt")
            negative.update(control_ok=False, reason="candidate_error")
            write_json(out / "summary.json", summary)
            lean_rows = []
            for row in batch["rows"]:
                accepted = row["id"] == success["id"]
                lean_rows.append({"id": row["id"], "accepted": accepted, "errors": [] if accepted else ["empty"],
                                  "reference_ok": False if accepted else None,
                                  "forward": None, "backward": None, "equivalent": None})
            write_json(out / "lean.json", {"batch_id": batch["batch_id"], "results": lean_rows})
            table = evaluate.report(out, out / "lean.json", out / "summary.json")
            self.assertEqual(table["pipe_bm25"]["discarded"], 0)
            self.assertEqual(table["pipe_bm25"]["strict_checked"], 2)
            self.assertEqual(table["pipe_bm25"]["tasks_with_accepted"], 1)
            self.assertEqual(table["pipe_bm25"]["tasks_with_equivalent"], 1)
            delta = table["pipe_bm25"]["paired_vs_empty"]
            self.assertEqual(delta["input_tokens"], {"mean": 20, "ci95": [20, 20], "tasks": 1, "pairs": 1})
            self.assertEqual(delta["strict"]["mean"], 1)
            self.assertEqual(delta["accepted"]["mean"], 1)
            self.assertEqual(table["bm25"]["paired_vs_empty"]["strict"]["pairs"], 0)
            markdown = (out / "table.md").read_text(encoding="utf-8")
            self.assertIn("не проверилось 1 из", markdown)
            self.assertIn("pipe_bm25 (неполный)", markdown)
            self.assertIn("bm25 (нет данных)", markdown)
            negative["verdict"] = "эквивалентно"
            write_json(out / "summary.json", summary)
            with self.assertRaisesRegex(ValueError, "accepted false controls"):
                evaluate.report(out, out / "lean.json", out / "summary.json")

    def test_bootstrap_uses_equal_task_weights(self):
        stats = evaluate.bootstrap([0, 1], [[0, 0], [0, 1], [1, 1]])
        self.assertEqual(stats, {"mean": .5, "ci95": [0, 1], "tasks": 2})


if __name__ == "__main__":
    unittest.main()
