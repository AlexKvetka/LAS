import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from analyze import effects, prepare, report
from build import HERE, P28, P31, make, p11
from p28.runtime import MUTATIONS


def kernel(mode):
    return runpy.run_path(str(HERE / f"kaggle_{mode}/kernel_script.py"))


class P29Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.design = p11.read_json(HERE / "design.json")

    def test_design(self):
        full = kernel("full")["P29_INPUTS"]
        probe = kernel("probe")["P29_INPUTS"]
        self.assertEqual(full, probe)
        self.assertEqual(len(full["prompts"]), 300)
        self.assertEqual(len(self.design["baselines"]), 52)
        self.assertEqual(self.design["generation"]["planned_before_cap"], 776)
        self.assertEqual(len(kernel("logprob")["P29_INPUTS"]["rows"]), 214)
        source = p11.read_json(P31 / "context.json")
        for r in full["prompts"]:
            gold = source[r["task_id"]]["gold"]["context"]
            drop = full["contexts"][r["task_id"]][r["arm"]]["context"]
            self.assertEqual(drop, [x for x in gold if x["name"] != r["element"]])
            self.assertEqual(full["meta"]["seeds"][r["id"]], make.seed_for(r))

    def test_generation_probe_gate_and_deadline(self):
        scope = kernel("full")
        run = scope["generation_main"]
        model = SimpleNamespace(generation_config=SimpleNamespace(eos_token_id=1))
        tok = lambda text, **kw: {"input_ids": text}
        tok.decode = lambda *a, **k: "stub"
        data = scope["P29_INPUTS"]
        data["prompts"] = data["prompts"][:3]
        clock = [0]
        called = []

        def load(meta):
            meta["accelerators"] = ["stub"]
            return model, tok

        def generate(model, tokenizer, rows, params):
            called.append((rows[0]["id"], params["max_time"]))
            clock[0] += 20
            return [10], [[1]]

        with TemporaryDirectory(dir=HERE) as temp, patch.dict(run.__globals__, {
            "load_model": load, "build_prompt": lambda _, p: p["context"],
            "generate_batch": generate, "extract_type": lambda *a, **k: "True",
            "perf_counter": lambda: clock[0],
        }):
            root = Path(temp)
            source = HERE / "kaggle_full/kernel_script.py"
            with self.assertRaisesRegex(RuntimeError, "this P29 build"):
                run(data, "full", source, root / "full", root)
            run(data, "probe", source, root / "probe", root)
            self.assertEqual(len(called), 2)
            self.assertEqual(called[0][1], 7 * 3600)
            run(data, "full", source, root / "full", root)
            self.assertEqual(len(called), 5)
            self.assertEqual(p11.read_json(root / "full/run_summary.json")["received"], 3)
            clock[0] = 0

            def delayed(*args):
                result = generate(*args)
                clock[0] = 7 * 3600
                return result

            with patch.dict(run.__globals__, {"generate_batch": delayed}):
                run(data, "full", source, root / "full", root)
            stop = p11.read_json(root / "full/run_summary.json")
            self.assertEqual((stop["status"], stop["sent"], stop["unsent"]), ("deadline", 1, 2))

    def test_logprob_probe_gate(self):
        scope = kernel("logprob")
        run = scope["logprob_main"]
        data = scope["P29_INPUTS"]
        data["rows"] = data["rows"][:3]
        calls = []

        def score(model, tok, row, prompt):
            calls.append((row["arm"], prompt))
            if len(calls) == 2 and fail[0]:
                raise RuntimeError("stub failure")
            return {"input_tokens": 1, "target_tokens": 2, "mean_logprob": -3.0}

        fail = [True]
        with TemporaryDirectory(dir=HERE) as temp, patch.dict(run.__globals__, {
            "load_model": lambda meta: (None, lambda text, **kw: {"input_ids": [1]}),
            "build_prompt": lambda tok, prompt: prompt["docstring"], "score_reference": score,
        }):
            out = Path(temp)
            with self.assertRaisesRegex(RuntimeError, "stub failure"):
                run(data, out)
            self.assertEqual(len(calls), 2)
            self.assertEqual(p11.read_json(out / "logprob_summary.json")["discarded"], 1)
            self.assertFalse((out / "logprob_probe_summary.json").exists())
            calls.clear()
            fail[0] = False
            run(data, out)
            self.assertEqual([arm for arm, _ in calls[:2]], ["gold", "drop01"])
            self.assertEqual(p11.read_json(out / "logprob_probe_summary.json")["received"], 2)
            self.assertEqual(len(p11.read_jsonl(out / "logprobs.jsonl")), 3)

    def test_chunked_logprobs_match_direct_random_qwen(self):
        import torch
        from transformers import Qwen2Config, Qwen2ForCausalLM

        torch.manual_seed(0)
        torch.set_num_threads(1)
        model = Qwen2ForCausalLM(Qwen2Config(vocab_size=43, hidden_size=32, intermediate_size=48,
                                            num_hidden_layers=2, num_attention_heads=4,
                                            num_key_value_heads=2)).eval()
        token_logprobs = kernel("logprob")["token_logprobs"]
        max_error = 0
        with torch.inference_mode():
            for n, m in ((1, 1), (17, 11), (32, 16), (41, 35)):
                prefix, target = torch.randint(0, 43, (1, n)), torch.randint(0, 43, (1, m))
                ids = torch.cat((prefix, target), dim=1)
                logits = model(input_ids=ids, use_cache=False).logits[:, n - 1:-1]
                direct = logits.log_softmax(-1).gather(-1, target[..., None]).squeeze(-1)
                chunked = token_logprobs(model, prefix, target, chunk=8, score_chunk=5)
                torch.testing.assert_close(direct, chunked, atol=1e-6, rtol=0)
                max_error = max(max_error, (direct - chunked).abs().max().item())
        print(f"Qwen2 max absolute token logprob error {max_error:.3g}")

    def test_cpu_prepare_and_analysis(self):
        tasks = ("d01", "d03", "d04")
        design = {**self.design, **{k: [r for r in self.design[k] if r["task_id"] in tasks
                                       and r["arm"] in {"gold", "drop01"}]
                                   for k in ("prompts", "baselines", "scores")}}

        def answers(rows):
            return [{k: r[k] for k in ("id", "prompt_id")} |
                    {"lean_type": "True", "input_tokens": 10, "output_tokens": 5} for r in rows]

        with TemporaryDirectory(dir=HERE) as temp:
            out = Path(temp)
            for filename, key in (("ablation", "prompts"), ("gold", "baselines")):
                (out / filename).write_text("".join(json.dumps(r) + "\n" for r in answers(design[key])))
            prepare(design, out / "ablation", out / "gold", out)
            batch = p11.read_json(out / "strict_batch.json")
            cpu_script = (out / "p28_cpu/kernel_script.py").read_text()
            self.assertTrue(cpu_script.startswith((P28 / "runtime.py").read_text()))
            summary = {"batch_id": batch["batch_id"], "physlib_commit": batch["physlib_commit"],
                       "failure": None, "mutations": {k: {"text": {"accepted": 10}} for k in MUTATIONS}}
            controls = {r["id"]: r["label"] for r in batch["rows"] if r.get("label")}
            results = [{"id": k, "verdict": "эквивалентно" if label == "same" else "не установлено",
                        "control_ok": True} for k, label in controls.items()]
            by_id = {r["id"]: r for r in design["prompts"]}
            for r in batch["rows"]:
                key = r["id"]
                if key in controls:
                    continue
                drop = by_id.get(key)
                failures = drop and drop["attempt"] <= tasks.index(drop["task_id"])
                results.append({"id": key, "reason": "candidate_error" if failures else None,
                                "errors": {}, "directions": {} if failures else {"forward": {}},
                                "verdict": "не установлено" if failures else "эквивалентно"})
            summary["results"] = results
            (out / "cpu-summary").write_text(json.dumps(summary))
            scores = [{**r, "mean_logprob": -2.0 - (tasks.index(r["task_id"]) if r["arm"] != "gold" else 0),
                       "target_tokens": 7} for r in design["scores"]]
            (out / "scores").write_text("".join(json.dumps(r) + "\n" for r in scores))
            report(design, out, out / "cpu-summary", out / "scores", 150)
            table = p11.read_json(out / "table.json")
            for metric in ("strict", "accepted"):
                self.assertTrue(table["correlations"][metric]["logprob_delta"]["passes_x2"])
                self.assertIsNone(table["correlations"][metric]["distance"]["spearman"])
            observed = p11.read_json(out / "observed.json")
            observed.pop(0)
            partial = effects(design, observed, {r["id"]: r for r in results}, scores)
            self.assertIn(3, [r["matched_attempts"] for r in partial])


if __name__ == "__main__":
    unittest.main()
