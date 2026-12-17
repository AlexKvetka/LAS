"""Добор в P38: граф из дампа Lean против PhysKG без unique_visible. Библиотечные запросы, эмбеддер из кеша P43."""
import json
import random
from pathlib import Path

from p38 import DEFAULT_CHARS, HERE, load_index, make_pipeline, p27

GRAPH = HERE.parents[1] / "zones/3_search/data/graph_visible_ec25441.json"


def main():
    data, ivan = load_index(), load_index(GRAPH)
    rows, dev, index, physical = data[:4]
    pipelines = {"lean": make_pipeline(data, "embeddings"), "physkg": make_pipeline(ivan, "embeddings")}
    names = sorted(set(pipelines["lean"].search.indices) & rows.keys() - {t.name for t in dev})
    requests, gold, counts = [], {}, p27.Counts()
    for name in names:
        targets = {n for n in rows[name]["type_deps"] if n in physical}
        text = (rows[name]["docstring"] or "").strip()
        if not targets or not text:
            counts["empty_gold_or_text"] += 1
            continue
        counts["accepted"] += 1
        gold[name] = targets
        requests.append({"id": name, "text": text})
    ranked = []
    for start in range(0, len(requests), 256):
        ranked += pipelines["lean"].rankings(requests[start:start + 256], 200)

    scores = {}
    capped = 0
    for row, (long, reason) in zip(requests, ranked, strict=True):
        if reason:
            counts["lost_" + reason] += 1
            continue
        name, ranking = row["id"], long[:20]
        found = {"search": set(ranking)}
        for budget in (None, DEFAULT_CHARS):
            for label, pipeline in pipelines.items():
                context = pipeline.context(name, ranking, budget)["context"]
                found[f"{label}/{budget or 'all'}"] = {e["name"] for e in context}
        for budget in ("all", str(DEFAULT_CHARS)):
            size = len(found[f"physkg/{budget}"])
            capped += size > len(long)
            found[f"search_same_size/{budget}"] = set(long[:size])
        for key, value in found.items():
            scores.setdefault(key, {}).setdefault(rows[name]["module"], []).append(
                (len(gold[name] & value) / len(gold[name]), len(value)))

    rng = random.Random(1)
    modules = sorted(scores["search"])
    samples = [rng.choices(modules, k=len(modules)) for _ in range(2000)]

    def mean(key, sample):
        values = [r for m in sample for r, _ in scores[key][m]]
        return sum(values) / len(values)

    result = {"queries": counts.result(), "modules": len(modules), "recall": {}}
    for key in scores:
        sizes = sorted(s for m in modules for _, s in scores[key][m])
        result["recall"][key] = {"percent": round(100 * mean(key, modules), 2), "median_size": sizes[len(sizes) // 2]}
    for budget in ("all", str(DEFAULT_CHARS)):
        for a, b in ((f"physkg/{budget}", f"search_same_size/{budget}"), (f"physkg/{budget}", f"lean/{budget}")):
            deltas = sorted(mean(a, s) - mean(b, s) for s in samples)
            result.setdefault("delta_pp", {})[f"{a} - {b}"] = [
                round(100 * v, 2) for v in (mean(a, modules) - mean(b, modules), deltas[49], deltas[1949])]
    result["same_size_capped"] = capped
    result["graph_index"] = ivan[-1]["graph_index"]
    text = json.dumps(result, ensure_ascii=False, indent=2)
    Path(HERE / "compare_graphs.json").write_text(text + "\n", encoding="utf-8")
    print(text)


if __name__ == "__main__":
    main()
