"""Offline tests with tiny random Qwen and synthetic Lean records."""
import json
import os
from pathlib import Path
import random
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

import torch
from transformers import Qwen2Config, Qwen2Model
from transformers.tokenization_utils_base import BatchEncoding

import prepare
import train


def fake_tokenizer(texts, **_):
    ids = [[int(text[-1]) + 1] for text in texts]
    return BatchEncoding(dict(input_ids=torch.tensor(ids), attention_mask=torch.ones(len(ids), 1, dtype=torch.long)))


fake_tokenizer.padding_side = "left"


def fixture():
    docs = [[f"d{i}", "", f"definition {i}"] for i in range(8)]

    def query(i, fold):
        return dict(name=f"{fold}{i}", module=f"Physlib.M{i % 2}", text=f"description {i}",
                    gold=dict(all=[f"d{i}"], physical=[f"d{i}"]))

    return dict(documents=docs, revision="a" * 40, corpus={}, edges={"d0": ["d1"]},
                train=[query(i, "train") for i in range(8)],
                mathlib=[query(i, "mathlib") for i in range(8)],
                validation=[query(i, "val") for i in range(8)],
                counts={k: {"discarded": {}} for k in ("train", "mathlib", "validation")})


def tiny_encoder():
    torch.manual_seed(0)
    config = Qwen2Config(vocab_size=16, hidden_size=16, intermediate_size=32, num_hidden_layers=1,
                         num_attention_heads=2, num_key_value_heads=2, use_cache=False)
    model = Qwen2Model(config)
    model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
    return train.Encoder(model, fake_tokenizer, "cpu")


def make_probe_queries(split, size):
    queries = [dict(name=f"{split}-{i}", module=f"Fixture.M{i % 2}", text="sought",
                    gold=dict(all=["d20"], physical=["d20"])) for i in range(size)]
    return dict(queries=queries, counts=train.Counts(accepted=size).result())


def probe_setup():
    from tokenizers import Tokenizer, models, pre_tokenizers
    from transformers import PreTrainedTokenizerFast

    # Two identical document embeddings tie at initialization. Training pulls
    # the independently trainable positive ahead of the twenty earlier names.
    tokenizer = Tokenizer(models.WordLevel(
        {"[PAD]": 0, "[UNK]": 1, "positive": 2, "negative": 3, "sought": 4}, unk_token="[UNK]"))
    tokenizer.pre_tokenizer = pre_tokenizers.WhitespaceSplit()
    tokenizer = PreTrainedTokenizerFast(tokenizer_object=tokenizer, pad_token="[PAD]",
                                        unk_token="[UNK]", padding_side="left",
                                        model_input_names=["input_ids", "attention_mask"])
    torch.set_num_threads(1)
    torch.manual_seed(train.SEED)
    model = Qwen2Model(Qwen2Config(vocab_size=5, hidden_size=16, intermediate_size=32, num_hidden_layers=1,
                                   num_attention_heads=2, num_key_value_heads=2, use_cache=False))
    model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
    with torch.no_grad():
        model.embed_tokens.weight[2].copy_(model.embed_tokens.weight[3])
    data = dict(documents=[[f"d{i:02}", "", "positive" if i == 20 else "negative"] for i in range(21)],
                revision="synthetic", corpus={}, edges={}, common_dependencies=[],
                validation_reference={"source": "synthetic tie", "recall@20": 0., "queries": 12},
                counts={})
    for split, size in (("train", 24), ("mathlib", 24), ("validation", 12)):
        cohort = make_probe_queries(split, size)
        data[split], data["counts"][split] = cohort["queries"], cohort["counts"]
    return data, train.Encoder(model, tokenizer, "cpu")


class P30Test(unittest.TestCase):
    def test_training_loss_decreases(self):
        data, encoder = fixture(), tiny_encoder()

        def opposite(texts, **kwargs):
            shifted = [f"{t[:-1]}{int(t[-1]) + 4}" if t.startswith("Instruct:") else t for t in texts]
            return fake_tokenizer(shifted, **kwargs)

        encoder.tokenizer = opposite
        docs = {d[0]: "\n".join(d) for d in data["documents"]}
        rows, counts = train.mine(data["train"][:4], [[f"d{i + 4}"] for i in range(4)])
        self.assertEqual(counts["accepted"], 4)
        opt = torch.optim.AdamW(encoder.model.parameters(), lr=.015)
        scaler = torch.cuda.amp.GradScaler(enabled=False)
        losses = [train.train_epoch(encoder, rows, docs, opt, scaler, random.Random(0), float("inf"), "stub",
                                    lambda *_: True)["loss"]
                  for _ in range(16)]
        self.assertGreater(losses[0], 0.5)
        self.assertLess(losses[-1], losses[0] / 2)
        print(f"stub loss {losses[0]:.6f} -> {losses[-1]:.6f}", flush=True)

    def test_probe_reads_only_stub_after_freeze(self):
        data, encoder = probe_setup()
        with TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
            out = Path(tmp)

            def read_test(docs):
                self.assertTrue((out / "test.started").exists())
                selection = json.loads((out / "selection.json").read_text())
                self.assertGreater(selection["arms"][selection["winner"]]["best"]["score"], selection["baseline"])
                return make_probe_queries("test", 8)

            with patch.object(train, "gpu_probe_test", side_effect=read_test) as stub, \
                 patch.object(train, "read_input") as read:
                train.run(data, encoder, out, True, time.monotonic() + 360)
                with self.assertRaisesRegex(RuntimeError, "Test already started"):
                    train.run(data, encoder, out, True, time.monotonic() + 360)
                stub.assert_called_once_with(data["documents"])
                read.assert_not_called()
            result = json.loads((out / "results.json").read_text())
            self.assertEqual(set(result["methods"]), {"base", "physics", "physics_mathlib"})
            self.assertEqual(result["methods"]["physics"]["gain"]["physical"]["graph"]["recall@20"], [1., 1., 1.])

    def test_gpu_entry_point_uses_stub_even_without_winner(self):
        data, encoder = probe_setup()
        with TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp, \
             patch.dict(os.environ, P30_OUT=tmp), patch.object(train, "LR", 0.), \
             patch.object(train, "read_input", return_value=data) as read, \
             patch.object(train, "load_encoder", return_value=encoder) as load, \
             patch.object(train, "log") as log:
            train.main(True)
            read.assert_called_once_with("p30-input")
            load.assert_called_once_with(data["revision"])
            result = json.loads((Path(tmp) / "results.json").read_text())
            self.assertIsNone(result["winner"])
            self.assertTrue(result["synthetic_test"])
            self.assertEqual(set(result["methods"]), {"base", "probe_unsaved"})
            self.assertFalse(list(Path(tmp).glob("*.pt")))
            messages = [call.args[0] for call in log.call_args_list]
            for gate in ("P43-baseline SKIP", "test-eligibility FAIL", "stub-test PASS", "wall-clock PASS"):
                self.assertTrue(any(message.startswith(f"GATE {gate}") for message in messages), gate)

    def test_baseline_guard_stops_before_mining_and_training(self):
        data, encoder = probe_setup()
        data["validation_reference"]["recall@20"] = .061
        with TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp, \
             patch.object(train, "mine") as mine, patch.object(train, "fit_arm") as fit, \
             patch.object(train, "read_input") as read:
            out = Path(tmp)
            with self.assertRaisesRegex(RuntimeError, "Validation baseline differs"):
                train.run(data, encoder, out, False, time.monotonic() + 60)
            self.assertEqual(json.loads((out / "baseline-full.json").read_text())["gap"], .061)
            mine.assert_not_called()
            fit.assert_not_called()
            read.assert_not_called()

    def test_tied_validation_does_not_save_or_read_test(self):
        data, encoder = probe_setup()
        with TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp, \
             patch.object(train, "LR", 0.), patch.object(train, "EPOCHS", 1), \
             patch.object(train, "read_input") as read:
            out = Path(tmp)
            train.run(data, encoder, out, False, time.monotonic() + 360)
            selection = json.loads((out / "selection.json").read_text())
            self.assertIsNone(selection["winner"])
            self.assertTrue((out / "physics-history.json").exists())
            self.assertFalse(list(out.glob("*.pt")))
            self.assertFalse((out / "test.started").exists())
            read.assert_not_called()

    def test_stops_at_step_50_after_regression(self):
        data, encoder = probe_setup()
        docs = {d[0]: "\n".join(d) for d in data["documents"]}
        rows, _ = train.mine(data["train"], [["d00"]] * len(data["train"]))
        summary = {"physical": {"graph": {"recall@20": [.75]}}}
        with TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
            out = Path(tmp)
            arm = train.fit_arm(encoder, "stub", rows * 20, docs, lambda _: (summary, []),
                                .8, out, time.monotonic() + 60, 2, 5)
            self.assertEqual(arm, {"best": None, "stop": "below_baseline"})
            history = json.loads((out / "stub-history.json").read_text())
            self.assertEqual([r["step"] for r in history], [50])
            self.assertFalse((out / "stub.pt").exists())

    def test_filters_positive_but_never_mines_known_targets_as_negatives(self):
        q = dict(text="test", gold=dict(all=["Real", "physical", "uncommon"], physical=["physical"]))
        ranking = [["Real", "physical", "uncommon", "negative"]]
        for common, expected in ((None, ["physical"]), ({"Real"}, ["physical", "uncommon"])):
            rows, counts = train.mine([q], ranking, common)
            self.assertEqual(counts["accepted"], 1)
            self.assertEqual(rows[0][1:], (expected, ["negative"], set(q["gold"]["all"])))
        q["gold"]["physical"] = []
        _, counts = train.mine([q], ranking)
        self.assertEqual(counts["discarded"], {"no_eligible_positive": 1})

    def test_legacy_positive_can_move_physical_target_down(self):
        margins = []
        for positives in (["d20"], ["d00", "d20"]):
            _, encoder = probe_setup()
            docs = dict(d00="negative", d20="positive", hard="[UNK]")
            query = train.query_text({"text": "sought"})
            rows = [(query, positives, ["hard"], {"d00", "d20"})]
            opt = torch.optim.AdamW(encoder.model.parameters(), lr=train.LR)
            train.infonce(encoder, rows, docs, random.Random(1)).backward()
            opt.step()
            with torch.no_grad():
                scores = encoder([query]) @ encoder([docs["d20"], docs["d00"]]).T
            margins.append((scores[0, 0] - scores[0, 1]).item())
        self.assertGreater(margins[0], 0.)
        self.assertLess(margins[1], 0.)

    def test_encoding_matches_p43_and_restores_float32_weights(self):
        _, encoder = probe_setup()
        texts = ["positive", train.query_text({"text": "sought"})]
        tokens = encoder.tokenizer(texts, padding=True, truncation=True, max_length=256, return_tensors="pt")
        self.assertEqual(tokens.attention_mask[0, 0].item(), 0)
        self.assertTrue(tokens.attention_mask[:, -1].all())
        self.assertEqual(texts[1], f"Instruct: {train.INSTRUCTION}\nQuery: sought")
        encoder.model.train()
        training = encoder(texts).detach()
        encoder.model.eval()
        with torch.no_grad():
            reference = torch.nn.functional.normalize(
                encoder.model(**tokens, use_cache=False).last_hidden_state[:, -1].float(), dim=-1)
        observed = torch.from_numpy(encoder.encode(texts, "stub", float("inf")))
        torch.testing.assert_close(training, reference)
        torch.testing.assert_close(observed, reference)
        torch.testing.assert_close(encoder(["positive"])[0], observed[0])

        # Exercise the same temporary dtype conversion on CPU tensors.
        parameter = next(encoder.model.parameters())
        exact = parameter.detach().clone()
        encoder.device = torch.device("cuda")
        with torch.inference_mode(), encoder.inference_precision():
            self.assertEqual(parameter.dtype, torch.float16)
            torch.testing.assert_close(parameter, exact.half(), atol=0, rtol=0)
        self.assertEqual(parameter.dtype, torch.float32)
        torch.testing.assert_close(parameter, exact, atol=0, rtol=0)

    def test_nonfinite_loss_stops_before_update(self):
        data, encoder = fixture(), tiny_encoder()
        original = next(encoder.model.parameters()).detach().clone()
        opt = torch.optim.AdamW(encoder.model.parameters(), lr=train.LR)
        scaler = torch.cuda.amp.GradScaler(enabled=False)
        with patch.object(train, "infonce", return_value=torch.tensor(float("nan"))):
            with self.assertRaisesRegex(FloatingPointError, "Non-finite InfoNCE"):
                train.train_epoch(encoder, [data["train"][0]], {}, opt, scaler, random.Random(0),
                                  float("inf"), "stub", lambda *_: True)
        torch.testing.assert_close(next(encoder.model.parameters()), original, atol=0, rtol=0)

    def test_no_reserved_theorem_in_frequency_or_training(self):
        def row(name, module, typ, deps=("D",), kind="theorem", doc="A relation between two continuous functions."):
            return dict(name=name, module=module, kind=kind, type=typ, type_deps=deps, docstring=doc)

        rows = {r["name"]: r for r in [
            row("train", "Physlib.Train", "train", ("D", "test")),
            row("test", "Physlib.Test", "reserved test"), row("dev", "Physlib.Dev", "reserved dev"),
            row("val", "Physlib.Val", "reserved val"),
            row("duplicateTest", "Mathlib.Test", "reserved  test"),
            row("duplicateDev", "Mathlib.Test", "reserved dev"),
            row("badDoc", "Mathlib.Test", "other", doc="`hidden` Note that the proof follows the preceding argument."),
            row("math", "Mathlib.Train", "other type", doc="Two continuous functions agree on `hidden` dense sets."),
            row("D", "Physlib.Test", "def", ("dev",), "def"),
        ]}
        split = dict(train=["Physlib.Train"], validation=["Physlib.Val"], test=["Physlib.Test"], dev=["Physlib.Dev"])
        with patch.object(prepare.p43, "closure_edges", wraps=prepare.p43.closure_edges) as graph:
            queries, counts, _, common = prepare.cohorts(rows, split, {"D"})
        self.assertEqual([q["name"] for q in queries["mathlib"]], ["math"])
        self.assertNotIn("hidden", queries["mathlib"][0]["text"])
        self.assertEqual(counts["mathlib"]["discarded"], {"reserved_type": 2, "uninformative": 1})
        sources = graph.call_args.args[0]
        self.assertEqual(set(sources), {"train", "D", "badDoc", "math"})
        self.assertEqual(sources["train"]["type_deps"], ("D",))
        self.assertEqual(sources["D"]["type_deps"], ())
        self.assertEqual(common, ["D"])


if __name__ == "__main__":
    torch.set_num_threads(1)
    unittest.main()
