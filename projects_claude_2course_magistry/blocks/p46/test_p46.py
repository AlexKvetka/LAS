import hashlib
import json

import numpy as np
import pytest
import torch
from transformers import GPT2Config, GPT2LMHeadModel

from analyze import bootstrap, outcomes, panels, read_scores, verdict
from build import freeze
from kaggle.kernel_script import run, score


class Tokenizer:
    bos_token_id = 0
    eos_token_id = 1

    def encode(self, value, *, add_special_tokens):
        assert not add_special_tokens
        return [2 + ord(c) % 30 for c in value]


@pytest.fixture
def tiny():
    torch.manual_seed(46)
    model = GPT2LMHeadModel(GPT2Config(vocab_size=32, n_positions=64, n_embd=16,
                                       n_layer=1, n_head=2)).eval()
    return model, Tokenizer()


@pytest.fixture
def frozen():
    gold = [{"name": name, "type": "Nat"} for name in ("Phys.foo", "Math.bar")]
    context = {"d01": {"gold": gold, "pipe_emb": [gold[0], {"name": "Nat.succ", "type": "Nat → Nat"}]}}
    return freeze(context, {"model_revision": "mock"},
                  {"Phys.foo": "Physlib", "Math.bar": "Mathlib"})


def test_cached_chunks_match_full_forward(tiny):
    model, tok = tiny
    for line in ("Phys.foo", "Phys.foo : Nat"):
        target = tok.encode(line, add_special_tokens=False)
        with torch.inference_mode():
            logits = model(torch.tensor([[tok.bos_token_id, *target[:-1]]])).logits[0]
            expected = -logits.log_softmax(-1)[range(len(target)), target].mean().item()
            observed = score(model, tok, line, chunk=3)
        assert observed == {"tokens": len(target), "nll": pytest.approx(expected, abs=1e-6)}


def test_probe_and_full(tiny, frozen, tmp_path):
    digest = hashlib.sha256(b"fixture").hexdigest()
    assert frozen["occurrences"] == {"gold": 2, "pipe_emb": 2}
    assert len(frozen["declarations"]) == 3
    run(frozen, digest, tmp_path, loader=lambda _: tiny)
    probe = json.loads((tmp_path / "perplexity_probe_summary.json").read_text())
    assert probe["status"] == "success" and probe["request_ids"] == [0, 1]
    assert len(read_scores(tmp_path, frozen, digest)) == 3


def test_failed_probe_never_scores_third(tiny, frozen, tmp_path):
    class Broken(Tokenizer):
        def encode(self, value, **kwargs):
            if value.startswith("Math.bar"):
                raise RuntimeError("stub failure")
            assert not value.startswith("Nat.succ")
            return super().encode(value, **kwargs)

    with pytest.raises(RuntimeError, match="stub failure"):
        run(frozen, "stub", tmp_path, loader=lambda _: (tiny[0], Broken()))
    summary = json.loads((tmp_path / "perplexity_summary.json").read_text())
    assert (summary["sent"], summary["received"], summary["discarded"], summary["unsent"]) == (2, 1, 1, 1)
    assert summary["discarded_by_reason"] == {"request_error": 1}
    assert summary["status"] == "error"
    assert not (tmp_path / "perplexity_probe_summary.json").exists()


def test_metrics_pair_attempts_and_map_p29_drops(frozen):
    answers = {("d01", "empty"): {1: "foo", 2: "Other.foo", 3: "barrier"},
               ("d01", "gold"): {1: "Phys.foo", 2: "foo bar", 4: "foo"}}
    lp = {("d01", "gold"): (-2, 12), ("d01", "drop01"): (-3, 12),
          ("d01", "drop02"): (-1, 12)}
    a, b = outcomes(frozen, answers, lp)
    assert (a["empty"], a["gold_gain"], a["p29_delta"]) == (1/3, 0.5, 1)
    assert (b["empty"], b["gold_gain"], b["p29_delta"]) == (0, 0.5, -1)
    reports = list(panels([a, b], {i: {k: {"nll": i, "tokens": 1}
                                      for k in ("name", "declaration")} for i in range(2)}, 10))
    assert len(reports) == 12 and all(r["n"] == 1 and "favors" not in r for r in reports)


def test_cluster_bootstrap_and_length_control():
    base = np.array([[1, 6, 1], [2, 5, 1], [3, 4, 2], [4, 3, 2], [5, 2, 3], [6, 1, 3]])
    point, ci, kept = bootstrap([base, base], 50)
    assert point == pytest.approx(-1) and ci == pytest.approx([-1, -1]) and kept == 50
    assert verdict("gold_gain", ci) == "гипотеза пользователя"
    assert verdict("p29_delta", [0.1, 0.8]) == "альтернатива"
    assert verdict("p29_delta", [-0.2, 0]) is None
    assert verdict("empty", ci) is None
    confounded = base.copy()
    confounded[:, 0] = confounded[:, 2]
    assert bootstrap([confounded, confounded], 50) == (None, None, 0)
