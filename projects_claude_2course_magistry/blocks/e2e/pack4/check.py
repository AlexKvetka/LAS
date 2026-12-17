"""Audit the upload and run its actual generation path on CPU."""

from collections import Counter
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

sys.dont_write_bytecode = True

from article import EDITORIAL, published_lines
from build import (BASE, BLOCKS, HERE, PUSH, SLUG, THEOREM_TEXT, definition_names,
                   digest, json_lines, live_contexts, read_package, replay, search_prompt,
                   selected_steps, unsafe)
from push import kernel_script as kernel


class Tokenizer:
    pad_token_id = 0

    def apply_chat_template(self, messages, **options):
        return messages[-1]["content"]

    def __call__(self, text, *, add_special_tokens, return_tensors=None):
        tokens = [ord(char) for char in text]
        return {"input_ids": torch.tensor([tokens]) if return_tensors else tokens}

    def decode(self, tokens, *, skip_special_tokens):
        assert tokens == [1, 2]
        return "</think>\ntheorem my_favorite_theorem : True := by trivial"


class Model:
    generation_config = SimpleNamespace(eos_token_id=2)

    def get_input_embeddings(self):
        return SimpleNamespace(weight=torch.empty(0))

    def __call__(self, *, input_ids, past_key_values, use_cache, logits_to_keep):
        assert input_ids.device.type == "cpu" and input_ids.shape[-1] <= 1024

    def generate(self, *, input_ids, attention_mask, past_key_values, pad_token_id, max_time, **params):
        assert params == kernel.P45_INPUTS["meta"]["generation_params"] and max_time > 0
        return torch.cat((input_ids, torch.tensor([[1, 2]])), dim=1)


def strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        yield from value
        for item in value.values():
            yield from strings(item)
    elif isinstance(value, list):
        for item in value:
            yield from strings(item)


def audit():
    assert published_lines(
        r"public\% rate \\% unpublished" "\n"
        r"% \iffalse" "\n"
        r"\iffalse skipped \ifnum 1=1 nested\fi \else also skipped\fi visible" "\n"
        r"prefix \begin{comment}" "\n"
        r"hidden \iffalse ignored" "\n"
        r"\end{comment} suffix"
    ) == [r"public\% rate \\", "", " visible", "prefix ", "", " suffix"]
    assert {path.name for path in PUSH.iterdir()} == {"kernel_script.py", "kernel-metadata.json"}
    template, data, entry = read_package(PUSH)
    base_template, baseline, base_entry = read_package(BASE)
    assert (template, entry) == (base_template, base_entry)
    assert data == kernel.P45_INPUTS
    assert kernel.run_shard.__defaults__ == (Path("/kaggle/working"),)
    assert "/kaggle/input" not in template
    files = [path.read_text(encoding="utf-8") for path in PUSH.iterdir()]
    assert all(not unsafe(text) for text in files)
    previous = {f"{replay.DOC}/{step['id']}": step for step in replay.steps()}
    previous_texts = {" ".join(step["text_span"].split()) for step in previous.values()}
    previous_texts |= {text.strip("«»").strip() for text in previous_texts}
    for text in (*files, *strings(data)):
        normalized = " ".join(text.split())
        assert not any(old and old in normalized for old in previous_texts), "Legacy text_span in push/"
    metadata = json.loads((BASE / "kernel-metadata.json").read_text(encoding="utf-8"))
    assert json.loads((PUSH / "kernel-metadata.json").read_text(encoding="utf-8")) == {
        **metadata, "id": f"[kaggle-user-4]/{SLUG}", "title": SLUG,
    }
    for key in set(baseline["meta"]) - {"variant", "seeds"}:
        assert data["meta"][key] == baseline["meta"][key]
    texts = selected_steps()
    source = live_contexts(texts)
    definitions = definition_names(source)
    ids = list(texts)
    assert list(data["contexts"]) == ids
    assert [(row["attempt"], row["task_id"]) for row in data["prompts"]] == [
        (attempt, step_id) for attempt in range(1, 5) for step_id in ids
    ]
    slots = sorted({row["task_id"] for row in baseline["prompts"]})
    slot_seeds = {(row["task_id"], row["attempt"]): baseline["meta"]["seeds"][row["id"]]
                  for row in baseline["prompts"]}
    step_slots = dict(zip(ids, slots[:len(ids)], strict=True))
    assert data["meta"]["seeds"] == {
        row["id"]: slot_seeds[step_slots[row["task_id"]], row["attempt"]]
        for row in data["prompts"]
    }
    for row in data["prompts"]:
        step_id, attempt = row["task_id"], row["attempt"]
        fields = dict(id=f"{step_id}/stepfun-7b-a{attempt}", task_id=step_id,
                      attempt=attempt, arm="live", round=1)
        assert row == dict(fields, prompt_id=digest(dict(fields, prompt=data["contexts"][step_id])))

    stats = Counter()
    for step_id, text, retrieved in source:
        prompt = data["contexts"][step_id]
        assert prompt == search_prompt(text, retrieved, definitions, stats)
        rendered = kernel.build_prompt(Tokenizer(), prompt)
        prefix = "Claim to formalize: "
        assert prefix + text + "\n" in rendered
        assert not EDITORIAL.search(prompt["docstring"])
        assert not unsafe(rendered.replace(prefix, "", 1))
        assert "Example theorem:" not in rendered
        retrieved_by_name = {row["name"]: row for row in retrieved}
        for item in prompt["context"]:
            original = retrieved_by_name[item["name"]]
            assert item["name"] in definitions and item["type"] == original["type"]
            assert item["docstring"] in ("", original["docstring"])
            assert not THEOREM_TEXT.search(item["docstring"])
            if item["name"].rsplit(".", 1)[-1] in previous[step_id]["lean_decl"]:
                assert original["source"] == "search"
    return stats


if __name__ == "__main__":
    stats = audit()

    import torch
    import transformers

    with TemporaryDirectory(dir=HERE) as scratch:
        output = Path(scratch)
        with patch.object(kernel, "load_model", return_value=(Model(), Tokenizer())), \
                patch.object(transformers, "set_seed", wraps=transformers.set_seed) as seed, \
                redirect_stdout(io.StringIO()):
            kernel.run_shard(kernel.P45_INPUTS, output=output)
        meta = json.loads((output / "meta.json").read_text(encoding="utf-8"))
        assert [call.args[0] for call in seed.call_args_list] == [
            meta["seeds"][request] for request in meta["request_ids"]
        ]
        summary = json.loads((output / "run_summary.json").read_text(encoding="utf-8"))
        attempts = len(kernel.P45_INPUTS["prompts"])
        assert summary == dict(planned=attempts, sent=attempts, received=attempts, discarded=0, unsent=0,
                               status="complete", reasons={})
        result = output / "block4.jsonl"
        with result.open("w", encoding="utf-8") as stream:
            subprocess.run([sys.executable, "-B", str(HERE / "collect.py"), str(output / "answers.jsonl")],
                           check=True, stdout=stream)
        subprocess.run([sys.executable, "-B", str(BLOCKS / "contracts/contracts.py"),
                        "check", "4", "out", str(result)], check=True)
        rows = json_lines(result)
        assert Counter(row["step_id"] for row in rows) == dict.fromkeys(kernel.P45_INPUTS["contexts"], 4)
        assert all(row["lean_type"] == "True" and row["tokens"] == 2 for row in rows)
        print(json.dumps(dict(stats, steps=len(kernel.P45_INPUTS["contexts"]),
                              attempts=len(rows), contract="ok")))
