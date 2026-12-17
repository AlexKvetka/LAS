"""Freeze P38 contexts and P31-matched StepFun requests offline."""

import ast
import json
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
P31 = HERE.parent / "p31"
sys.path.insert(0, str(HERE.parent / "p11"))
import p11
from stepfun.kernel_template import build_prompt

MODES = {"pipe_bm25": "bm25", "pipe_emb": "embeddings"}
LIMIT = 12_000
TOP_K = 20


def p31_inputs():
    def read(mode):
        directory = P31 / f"kaggle_{mode}"
        source = (directory / "kernel_script.py").read_text(encoding="utf-8")
        code, frozen = source.split("\n# P31 frozen inputs\n", 1)
        settings = ast.parse(frozen.split("\n# P31 entry point\n", 1)[0]).body[0].value
        return code, json.loads(ast.literal_eval(settings.args[0]))

    code, full = read("full")
    probe_code, probe = read("probe")
    settings = ("model_id", "model_revision", "dtype", "generation_params", "base_seed")
    if code != probe_code or any(full["meta"][k] != probe["meta"][k] for k in settings):
        raise ValueError("P31 full and probe generation differ")
    return code, full


def reject_target(task, entries):
    names = p11.Corpus([], [task]).reference_names
    original = p11.DOCSPACE.sub(" ", task.original).strip()
    if any(names.search(entry["name"]) or names.search(entry["type"])
           or names.search(entry["docstring"] or "")
           or p11.DOCSPACE.sub(" ", entry["type"]).strip() == original
           or (entry["docstring"] and p11.normalize_doc(entry["docstring"])
               == p11.normalize_doc(task.docstring))
           for entry in entries):
        raise ValueError(f"{task.id} has a target theorem in its context")


def make_contexts(tasks, baseline, pipelines):
    requests = [{"id": t.id, "text": t.docstring} for t in tasks]
    context, counts = {t.id: {} for t in tasks}, {t.id: {} for t in tasks}
    for arm, pipeline in pipelines.items():
        for task, (ranking, reason) in zip(tasks, pipeline.rankings(requests, TOP_K), strict=True):
            output = pipeline.context(task.id, ranking, LIMIT, reason)
            if reason or output["counts"]["characters"] > LIMIT:
                raise ValueError(f"{task.id} {arm}: {reason or 'character limit exceeded'}")
            entries = output["context"]
            reject_target(task, entries)
            context[task.id][arm] = {"docstring": baseline[task.id]["empty"]["docstring"],
                                     "context": entries}
            counts[task.id][arm] = output["counts"]
    return context, counts


def make_payload(full, contexts, gold50):
    schedule = random.Random(full["meta"]["base_seed"])
    groups = {}
    for row in full["prompts"]:
        key = row["task_id"], row["attempt"]
        seed = full["meta"]["seeds"][row["id"]]
        if groups.setdefault(key, seed) != seed or row["round"] != 1:
            raise ValueError(f"Inconsistent P31 seed or round for {key}")
    if groups.keys() != {(task, a) for task in contexts for a in range(1, 5)}:
        raise ValueError("P31 schedule does not cover the expected task attempts")

    prompts, seeds = [], {}
    for (task, attempt), seed in groups.items():
        for arm in schedule.sample(list(MODES), len(MODES)):
            row = {"id": f"p39-{task}-{arm}-a{attempt}", "task_id": task,
                   "arm": arm, "round": 1, "attempt": attempt}
            prompts.append({**row, "prompt_id": p11.digest({**row, "prompt": contexts[task][arm]})})
            seeds[row["id"]] = seed
    return {"prompts": prompts, "contexts": contexts, "p31_gold50": gold50,
            "meta": {**full["meta"], "seeds": seeds}}


def write_package(code, data, mode, metadata):
    out = HERE / f"kaggle_{mode}"
    frozen = json.dumps(data, ensure_ascii=True, separators=(",", ":"))
    script = (code + f"\n# P39 frozen inputs\nP39_INPUTS = json.loads({frozen!r})\n"
              f"\nif __name__ == '__main__':\n    p39_main(P39_INPUTS, {mode!r}, Path(__file__))\n")
    metadata = {
        **metadata, "id": f"korol2000bc/p39-{mode}", "title": f"P39 {mode} 2xT4",
        "kernel_sources": ["korol2000bc/p39-probe"] if mode == "full" else [],
    }
    out.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=out) as temp:
        stage = Path(temp)
        p11.publish(stage / "kernel_script.py", script)
        p11.publish_json(stage / "kernel-metadata.json", metadata)
        for path in stage.iterdir():
            path.replace(out / path.name)


class PlainMessages:
    def apply_chat_template(self, messages, **kwargs):
        return "\n".join(message["content"] for message in messages)


def build():
    sys.path.insert(0, str(HERE.parent / "p38"))
    import p38

    code, full = p31_inputs()
    baseline = p11.read_json(P31 / "context.json")
    design = p11.read_json(P31 / "design.json")
    info = p11.corpus_info(p38.p27.DUMP)
    if (baseline != full["contexts"] or full["prompts"] != design["prompts"]
            or (info["commit"], info["sha256"]) != (design["physlib_commit"], design["corpus_sha256"])):
        raise ValueError("P31 context, schedule or corpus differs from frozen inputs")
    index = p38.load_index()
    tasks = index[1]
    guard = index[2].reference_names
    if {t.id: guard.sub("[reference hidden]", t.docstring) for t in tasks} != {
            key: arms["empty"]["docstring"] for key, arms in baseline.items()}:
        raise ValueError("P38 dev tasks differ from P31")
    pipelines = {arm: p38.make_pipeline(index, mode) for arm, mode in MODES.items()}
    contexts, counts = make_contexts(tasks, baseline, pipelines)
    gold50 = {task: arms["gold50"] for task, arms in baseline.items()}
    data = make_payload(full, contexts, gold50)
    maximum = {}
    buckets = {"gold50": gold50, **{arm: {task: arms[arm] for task, arms in contexts.items()} for arm in MODES}}
    for arm, prompts in buckets.items():
        chars, task = max((len(build_prompt(PlainMessages(), prompt)), task) for task, prompt in prompts.items())
        maximum[arm] = {"task_id": task, "characters": chars}
    p11.publish_json(HERE / "context.json", contexts)
    p11.publish_json(HERE / "design.json", {**design, "prompts": data["prompts"],
                     "retrieval": counts, "prompt_character_maxima": maximum})
    metadata = p11.read_json(P31 / "kaggle_full/kernel-metadata.json")
    code += "\n\n" + (HERE / "runtime.py").read_text(encoding="utf-8")
    for mode in ("probe", "full"):
        write_package(code, data, mode, metadata)
    print(json.dumps({**index[-1], "tasks": len(tasks), "contexts": len(tasks) * len(MODES),
                      "prompts": len(data["prompts"]), "sent": 0, "prompt_character_maxima": maximum}))


if __name__ == "__main__":
    build()
