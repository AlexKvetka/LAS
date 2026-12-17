import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from build import HERE, VARIANTS, build, load_variant, payload, split
from collect import collect


def kernel(variant="gold_all"):
    shared, _, _ = load_variant(variant)
    scope = {"__name__": "p47_test_kernel"}
    exec(compile(shared + (HERE / "runtime.py").read_text(), "kernel_script.py", "exec"), scope)
    return scope


def triples(data):
    seeds = data["meta"]["seeds"]
    return {row["id"]: json.dumps([row["id"], row["prompt"], seeds[row["id"]]],
                                 ensure_ascii=False).encode() for row in data["rows"]}


class Packaging(unittest.TestCase):
    def test_split_and_screen(self):
        for variant in VARIANTS:
            _, data, _ = load_variant(variant)
            original = triples(payload(data, data["prompts"]))
            self.assertEqual(len(original), 80)
            for parts in (1, 3, 20):
                ordered, groups = split(data, parts)
                self.assertEqual(ordered, data["prompts"])
                task_sets = [{row["task_id"] for row in group} for group in groups]
                self.assertEqual(sum(map(len, task_sets)), len(set.union(*task_sets)))
                joined = {}
                for group in groups:
                    subset = triples(payload(data, group))
                    self.assertFalse(joined.keys() & subset.keys())
                    self.assertEqual(list(subset), [key for key in original if key in subset])
                    joined.update(subset)
                self.assertEqual(joined, original)
            screen, _ = split(data, 3, screen=True)
            self.assertEqual(len({r["task_id"] for r in screen}), 20)
            self.assertTrue(all(r["attempt"] == 1 for r in screen))
            self.assertEqual(triples(payload(data, screen)), {r["id"]: original[r["id"]] for r in screen})

    def test_packages_and_collector(self):
        with tempfile.TemporaryDirectory(dir=HERE) as tmp, contextlib.redirect_stdout(io.StringIO()):
            root = Path(tmp)
            build(root, ["header"], parts=3, screen=True, batch=4)
            manifest = json.loads((root / "manifest.json").read_text())
            plan = manifest["header"]
            _, data, _ = load_variant("header")
            original = triples(payload(data, data["prompts"]))
            for slug, expected in plan["shards"].items():
                folder = root / slug
                metadata = json.loads((folder / "kernel-metadata.json").read_text())
                self.assertEqual(metadata["id"], f"OWNER/{slug}")
                source = (folder / "kernel_script.py").read_text()
                scope = {"__name__": "p47_test_kernel"}
                exec(compile(source, str(folder), "exec"), scope)
                self.assertIn("run_shard(INPUTS, batch=4)", source)
                self.assertEqual(triples(scope["INPUTS"]), {key: original[key] for key in expected})
                path = folder / "answers.jsonl"
                lines = [json.dumps(dict(id=key, prompt_id=value, output_tokens=3)) + "\n"
                         for key, value in reversed(list(expected.items()))]
                path.write_text("".join(lines))
            collect(manifest, root, root / "merged")
            answers = (root / "merged/p45-header/answers.jsonl").read_text().splitlines()
            self.assertEqual([json.loads(line)["id"] for line in answers], plan["order"])
            path.write_text("".join(lines[:-1]))
            with self.assertRaisesRegex(ValueError, "missing"):
                collect(manifest, root, root / "missing")
            path.write_text("".join(lines + lines[:1]))
            with self.assertRaisesRegex(ValueError, "duplicate"):
                collect(manifest, root, root / "duplicate")
            invalid = {**json.loads(lines[0]), "prompt_id": "wrong"}
            path.write_text(json.dumps(invalid) + "\n")
            with self.assertRaisesRegex(ValueError, "prompt_id"):
                collect(manifest, root, root / "invalid")

    def test_probe_package_and_distinct_longest(self):
        with tempfile.TemporaryDirectory(dir=HERE) as tmp, contextlib.redirect_stdout(io.StringIO()):
            root = Path(tmp)
            build(root, VARIANTS, probe=True)
            folder = root / "p47-probe"
            metadata = json.loads((folder / "kernel-metadata.json").read_text())
            self.assertEqual(metadata["id"], "OWNER/p47-probe")
            source = (folder / "kernel_script.py").read_text()
            scope = {"__name__": "p47_test_kernel"}
            exec(compile(source, str(folder), "exec"), scope)
            rows = scope["INPUTS"]["rows"]
            self.assertEqual(len(rows), 100)
            tokenizer = lambda text, **kwargs: {"input_ids": range(len(text))}
            scope["build_prompt"] = lambda tok, prompt: prompt
            fixture = [dict(prompt=text) for text in ("a", "aaaaa", "aaa", "aa", "aaaaa", "aaaa")]
            picked = scope["longest_prompts"](fixture, tokenizer)
            self.assertEqual([row["prompt"] for row in picked], ["aaaaa", "aaaa", "aaa", "aa"])


class Runtime(unittest.TestCase):
    def test_oom_retry(self):
        from types import SimpleNamespace
        import torch

        rows = [dict(id=str(i), prompt_id=f"p{i}") for i in range(5)]
        meta = dict(seeds={str(i): 100 + i for i in range(5)}, generation_params={"max_new_tokens": 2})
        model = SimpleNamespace(generation_config=SimpleNamespace(eos_token_id=2))
        tokenizer = SimpleNamespace(decode=lambda *args, **kwargs: "theorem my_favorite_theorem : True := by trivial")
        calls, answers = [], []

        def generate(model, tokenizer, group, params, seeds):
            calls.append(seeds)
            if len(group) > 2 or seeds == [104]:
                raise torch.cuda.OutOfMemoryError("stub")
            return [3] * len(group), [[2]] * len(group)

        with contextlib.redirect_stdout(io.StringIO()) as log, patch("transformers.set_seed"):
            counts = kernel()["execute"](rows, meta, model, tokenizer, 4, 10, answers.append,
                                         generate=generate, clock=lambda: 0)
        self.assertIn("batch 4 -> 2", log.getvalue())
        self.assertEqual(calls, [[100, 101, 102, 103], [100, 101], [102, 103], [104]])
        self.assertEqual([row["id"] for row in answers], [row["id"] for row in rows])
        self.assertEqual([counts[k] for k in ("sent", "received", "discarded", "oom", "unsent")],
                         [5, 4, 1, 2, 0])

    def test_tiny_qwen_greedy(self):
        import torch
        from transformers import Qwen2Config, Qwen2ForCausalLM

        torch.set_num_threads(1)
        torch.manual_seed(0)
        config = Qwen2Config(vocab_size=97, hidden_size=32, intermediate_size=64, num_hidden_layers=2,
                             num_attention_heads=4, num_key_value_heads=2, max_position_embeddings=256,
                             eos_token_id=None, pad_token_id=0)
        model = Qwen2ForCausalLM(config).eval()
        sample = {str(n): torch.randint(3, 97, (n,)).tolist() for n in (1, 11, 37, 53)}

        class Tokenizer:
            pad_token_id = 0

            def __call__(self, texts, **kwargs):
                ids = [sample[text] for text in texts]
                padding = [max(map(len, ids)) - len(row) for row in ids]
                self_test.assertEqual(self.padding_side, "left")
                return {key: torch.tensor(value) for key, value in {
                    "input_ids": [[0] * p + row for p, row in zip(padding, ids)],
                    "attention_mask": [[0] * p + [1] * len(row) for p, row in zip(padding, ids)],
                }.items()}

        self_test = self
        scope = kernel()
        scope.update(PREFILL_CHUNK=8, build_prompt=lambda tok, prompt: prompt)
        rows = [dict(prompt=text) for text in sample]
        tokenizer = Tokenizer()
        generate = scope["generate_batch"]
        params = dict(do_sample=False, max_new_tokens=12)
        with torch.inference_mode():
            lengths, batched = generate(model, tokenizer, rows, params)
            singles = [generate(model, tokenizer, [row], params)[1][0] for row in rows]
            native = []
            for tokens in sample.values():
                ids = torch.tensor([tokens])
                out = model.generate(input_ids=ids, attention_mask=torch.ones_like(ids), **params)
                native.append(out[0, len(tokens):].tolist())
            sampled = generate(model, tokenizer, rows, {**params, "do_sample": True, "top_k": 5},
                               [11, 12, 13, 14])[1]
        self.assertEqual(lengths, [1, 11, 37, 53])
        self.assertEqual(batched, singles)
        self.assertEqual(batched, native)
        self.assertEqual(list(map(len, sampled)), [12] * 4)


if __name__ == "__main__":
    unittest.main()
