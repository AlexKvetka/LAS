"""Build the six P31 Kaggle shards from the frozen P31 and P39 contexts."""

import ast
from collections import Counter
from inspect import getsource
import json
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
P11 = HERE.parent / "p11"
SHARDS = HERE / "shards"
sys.path.insert(0, str(P11))

import p11
from stepfun import make
from runtime import PREFILL_CHUNK, generate_batch, pack_json, save_json as write_json

LOCAL = ("empty", "bm25", "gold", "gold10")
PIPE = ("pipe_bm25", "pipe_emb")
VARIANTS = LOCAL + PIPE
SEED = make.BASE_SEED
ATTEMPTS = 4


def load_contexts(tasks, local, pipeline):
    expected = {task.id for task in tasks}
    if len(expected) != 20 or local.keys() != expected or pipeline.keys() != expected:
        raise ValueError("P31 and P39 contexts must cover the same 20 dev tasks")
    contexts = {}
    for task in tasks:
        task_id = task.id
        docstring = local[task_id]["empty"]["docstring"]
        arms = {arm: (local if arm in LOCAL else pipeline)[task_id][arm] for arm in VARIANTS}
        for arm, prompt in arms.items():
            entries = prompt["context"]
            safe = p11.Corpus(entries, tasks)
            if (prompt["docstring"] != docstring or len(safe.entries) != len(entries)
                    or any(safe.reference_names.search(entry["name"]) for entry in entries)
                    or safe.reference_names.search(docstring)):
                raise ValueError(f"Unexpected task text or unsafe context for {task_id}/{arm}")
        contexts[task_id] = arms
    return contexts


def make_prompts(contexts):
    schedule = random.Random(SEED)
    rows = []
    for attempt in range(1, ATTEMPTS + 1):
        for task in schedule.sample(list(contexts), len(contexts)):
            for arm in VARIANTS:
                row = {"id": f"p31-{task}-{arm}-a{attempt}", "task_id": task,
                       "arm": arm, "round": 1, "attempt": attempt, "prompt": contexts[task][arm]}
                rows.append({**row, "prompt_id": p11.digest(row)})
    return rows


def package(prompts, variant, out):
    with TemporaryDirectory(dir=HERE) as temp:
        work = Path(temp)
        (work / "prompts.jsonl").write_text("".join(p11.json_text(row) + "\n" for row in prompts),
                                          encoding="utf-8")
        make.build(work, out=work)
        script = (work / "kernel_script.py").read_text(encoding="utf-8")
        template, entry = script.rsplit('\n\nif __name__ == "__main__":', 1)
        call = ast.parse(entry.strip()).body[0].value
        data = json.loads(ast.literal_eval(call.args[0].args[0]))
        metadata = p11.read_json(work / "kernel-metadata.json")
    data["meta"]["generation_params"].update(temperature=0.6, top_p=0.95, max_new_tokens=6144)
    data["meta"]["variant"] = variant
    data["contexts"] = {row["task_id"]: row.pop("prompt") for row in data["prompts"]}
    shared = f"PREFILL_CHUNK = {PREFILL_CHUNK}\n\n{getsource(generate_batch)}\n{getsource(write_json)}"
    runtime = (HERE / "shard_runtime.py").read_text(encoding="utf-8")
    payload = pack_json(data)
    launch = f"\nP31_INPUTS = json.loads({payload!r})\n\nif __name__ == '__main__':\n    run_shard(P31_INPUTS)\n"
    slug = f"p31-{variant.replace('_', '-')}"
    out.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out) as temp:
        stage = Path(temp)
        (stage / "kernel_script.py").write_text(f"{template}\n\n{runtime}\n{shared}\n{launch}",
                                                encoding="utf-8")
        write_json(stage / "kernel-metadata.json",
                   {**metadata, "id": f"OWNER/{slug}", "title": slug,
                    "enable_gpu": True, "enable_internet": True, "kernel_sources": []})
        for path in stage.iterdir():
            path.replace(out / path.name)


def build(out=SHARDS):
    tasks, _ = p11.read_dev(p11.PAIRS)
    design = p11.read_json(HERE / "design.json")
    if (design["physlib_commit"], design["corpus_sha256"]) != (p11.PHYS_REV, p11.PAIRS_DUMP):
        raise ValueError("Unexpected Physlib revision or corpus")
    contexts = load_contexts(tasks, p11.read_json(HERE / "context.json"),
                             p11.read_json(HERE.parent / "p39/context.json"))
    prompts = make_prompts(contexts)
    for variant in VARIANTS:
        package([row for row in prompts if row["arm"] == variant], variant, out / variant)
    write_json(out / "context.json", contexts)
    write_json(out / "design.json", {**design, "prompts": [
        {k: v for k, v in row.items() if k != "prompt"} for row in prompts
    ]})
    print(json.dumps({"contexts_received": sum(map(len, contexts.values())), "discarded": 0,
                      "prompts_built": dict(Counter(row["arm"] for row in prompts)), "sent": 0}))


if __name__ == "__main__":
    build()
