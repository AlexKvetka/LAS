"""Freeze P29 packages from the existing P31 design and the dev-only P15 export."""
import ast
from collections import Counter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
P31 = HERE.parent / "p31"
P28 = HERE.parent / "p28"
sys.path[:0] = [str(HERE.parent), str(P31)]
from p31.build import CORPUS, decl_rows, make, p11, write_json
from p31.runtime import pack_json


def dev_tasks():
    rows = p11.read_json(HERE.parent / "p15/dev.json")
    if len(rows) != 20 or any(r["split"] != "dev" for r in rows):
        raise ValueError("Expected the P15 dev-only export")
    return {f"d{i:02}": r for i, r in enumerate(rows, 1)}


def gold_contexts():
    return {key: arms["gold"] for key, arms in p11.read_json(P31 / "context.json").items()}


def features(tasks, contexts, corpus):
    elements = {e["name"] for gold in contexts.values() for e in gold["context"]}
    refs = {row["name"] for row in tasks.values()}
    modules, dependencies, frequency = {}, {}, Counter()
    for row in decl_rows(corpus):
        name = row["name"]
        type_deps = set(row["type_deps"])
        frequency.update(((type_deps | set(row["value_deps"])) - {name}) & elements)
        if name in elements or name in refs:
            modules[name] = row["module"]
        if name in refs:
            dependencies[name] = type_deps
    return {
        key: {e: {"in_type": True, "distance": 1, "frequency": frequency[e],
                  "same_module": modules[e] == modules[task["name"]]}
              for e in gold_names(key, task, contexts, dependencies)}
        for key, task in tasks.items()
    }


def gold_names(key, task, contexts, dependencies):
    names = [e["name"] for e in contexts[key]["context"]]
    if not set(names) <= dependencies[task["name"]] or len(set(names)) != len(names):
        raise ValueError(f"{key}: P31 gold disagrees with the dev export or corpus")
    return names


def requests(gold, baselines):
    size = {key: len(row["context"]) for key, row in gold.items()}
    total = 4 * sum(size.values())
    excluded = {key: n for key, n in size.items() if total > 400 and n > 10}
    prompts, contexts, scores = [], {}, []
    for key, full in gold.items():
        contexts[key] = {"gold": full}
        for i, e in enumerate(full["context"], 1):
            contexts[key][f"drop{i:02}"] = {
                **full, "context": [x for x in full["context"] if x["name"] != e["name"]]}
        for arm, prompt in contexts[key].items():
            row = {"id": f"p29-lp-{key}-{arm}", "task_id": key, "arm": arm}
            scores.append({**row, "prompt": prompt})
    for base in baselines:
        key = base["task_id"]
        if key in excluded:
            continue
        for i, e in enumerate(gold[key]["context"], 1):
            arm = f"drop{i:02}"
            row = {**base, "id": f"p29-{key}-{arm}-a{base['attempt']}", "arm": arm,
                   "element": e["name"], "baseline_id": base["id"]}
            del row["prompt_id"]
            prompts.append({**row, "prompt_id": p11.digest({**row, "prompt": contexts[key][arm]})})
    return prompts, contexts, scores, {"planned_before_cap": total, "planned": len(prompts),
                                       "excluded_tasks": excluded, "discarded": total - len(prompts),
                                       "discarded_by_reason": {"gold_over_10": total - len(prompts)}}


def emit(directory, code, entry, payload, metadata):
    out = HERE / directory
    out.mkdir(exist_ok=True)
    (out / "kernel_script.py").write_text(
        code + f"\n# P29 frozen inputs\nP29_INPUTS = json.loads({pack_json(payload)!r})\n"
        f"\nif __name__ == '__main__':\n    {entry}\n", encoding="utf-8")
    write_json(out / "kernel-metadata.json", metadata)


def build():
    original = (P31 / "kaggle_full/kernel_script.py").read_text(encoding="utf-8")
    code, frozen = original.split("\n# P31 frozen inputs\n", 1)
    if not code.endswith((P31 / "runtime.py").read_text(encoding="utf-8")):
        raise ValueError("P31 frozen kernel differs from runtime.py")
    call = ast.parse(frozen.splitlines()[0]).body[0].value
    p31 = json.loads(ast.literal_eval(call.args[0]))
    design = p11.read_json(P31 / "design.json")
    gold, tasks = gold_contexts(), dev_tasks()
    baselines = [row for row in design["prompts"] if row["arm"] == "gold"]
    if (design["prompts"] != p31["prompts"] or gold.keys() != tasks.keys()
            or len(baselines) != 4 * len(gold)
            or {(r["task_id"], r["attempt"]) for r in baselines} !=
            {(key, a) for key in gold for a in range(1, 5)}
            or any(p31["contexts"][key]["gold"] != gold[key] for key in gold)):
        raise ValueError("P31 frozen inputs disagree with its design")
    info = p11.corpus_info(CORPUS)
    if (info["sha256"], info["commit"]) != (design["corpus_sha256"], design["physlib_commit"]):
        raise ValueError("Wrong graph corpus")
    prompts, contexts, scores, counts = requests(gold, baselines)
    baseline_ids = {r["baseline_id"] for r in prompts}
    baselines = [r for r in baselines if r["id"] in baseline_ids]
    meta = p31["meta"]
    seeds = {r["id"]: meta["seeds"][r["baseline_id"]] for r in prompts}
    if any(seeds[r["id"]] != make.seed_for(r) for r in prompts):
        raise ValueError("Seeds disagree with P31")
    gen = {"prompts": prompts, "meta": {**meta, "seeds": seeds},
           "contexts": {key: arms for key, arms in contexts.items() if key not in counts["excluded_tasks"]}}
    for row in scores:
        row["target"] = tasks[row["task_id"]]["original"]
        row["prompt_id"] = p11.digest(row)
    score_index = [{k: v for k, v in row.items() if k not in {"prompt", "target"}} for row in scores]
    lp = {"rows": score_index, "gold": gold, "targets": {key: row["original"] for key, row in tasks.items()},
          "meta": {k: v for k, v in meta.items() if k not in {"seeds", "generation_params"}}}
    metadata = p11.read_json(P31 / "kaggle_full/kernel-metadata.json")
    runtime = (HERE / "run_generation.py").read_text(encoding="utf-8")
    for mode in ("probe", "full", "logprob"):
        kind = f"p29-{mode}"
        source = (HERE / "logprob.py").read_text(encoding="utf-8") if mode == "logprob" else runtime
        entry = ("logprob_main(P29_INPUTS)" if mode == "logprob" else
                 f"generation_main(P29_INPUTS, {mode!r}, Path(__file__))")
        emit(f"kaggle_{mode}", code + "\n\n" + source, entry, lp if mode == "logprob" else gen,
             {**metadata, "id": f"korol2000bc/{kind}", "title": kind,
              "kernel_sources": ["korol2000bc/p29-probe"] if mode == "full" else []})
    write_json(HERE / "design.json", {
        "physlib_commit": design["physlib_commit"], "corpus_sha256": design["corpus_sha256"],
        "generation": counts, "prompts": prompts, "baselines": baselines,
        "scores": score_index,
        "graph": features(tasks, gold, CORPUS),
    })
    print(json.dumps({"generation": counts, "logprob": {"planned": len(scores), "probe": 2},
                      "sent": 0, "received": 0}))


if __name__ == "__main__":
    build()
