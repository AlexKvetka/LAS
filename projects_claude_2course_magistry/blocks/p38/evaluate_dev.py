"""Write the offline P38 dev comparison to REPORT.md."""
from itertools import islice
import json
from statistics import mean, median

from p38 import DEFAULT_CHARS, HERE, VECTORS, load_index, make_pipeline, p27, read_json

K = 20


def recall(gold, names):
    return len(gold & names) / len(gold)


def sizes(values):
    return f"{min(values)} / {median(values):g} / {max(values)}"


def main():
    data = load_index()
    rows, dev, _, physical, _, counts = data
    requests = [{"id": task.id, "text": task.docstring} for task in dev]
    reference = read_json(VECTORS / "results.json")
    with (VECTORS / "per_query.jsonl").open(encoding="utf-8") as stream:
        per_query = {row["name"]: row for row in map(json.loads, islice(stream, len(dev)))
                     if row["cohort"] == "dev"}
    assert set(per_query) == {task.name for task in dev}
    stats, comparisons, differences = [], [], []
    for mode, label in (("bm25", "bm25"), ("embeddings", "qwen")):
        pipeline = make_pipeline(data, mode)
        ranked = pipeline.rankings(requests, K)
        measured, top_phys = {None: [], DEFAULT_CHARS: []}, []
        for task, (ranking, error) in zip(dev, ranked, strict=True):
            assert error is None and len(ranking) == K and task.name not in ranking
            gold = {n for n in rows[task.name]["type_deps"]
                    if n in rows and rows[n]["kind"] in p27.DEF_KINDS}
            gold_phys = gold & physical
            top_phys.append(recall(gold_phys, set(ranking)))
            upstream = per_query[task.name][label]
            assert (len(gold), len(gold_phys)) == (upstream["all"]["gold"], upstream["physical"]["gold"])
            for budget, metrics in measured.items():
                result = pipeline.context(task.id, ranking, budget)
                names = {item["name"] for item in result["context"]}
                assert task.name not in names
                counts_row = result["counts"]
                metrics.append((recall(gold, names), recall(gold_phys, names), gold_phys <= names,
                                len(names), counts_row["characters"], counts_row["context"]["discarded"]["char_limit"]))
                if budget is None:
                    local = [len(names), len(gold_phys & set(ranking)), len(gold_phys & names)]
                    expected = upstream["lean"][str(K)][:3]
                    all_hits = len(gold & set(ranking))
                    expected_all = upstream["all"]["hits"][reference["cuts"].index(K)]
                    if local != expected or all_hits != expected_all:
                        differences.append(f"{mode} {task.id}: {local} ↔ {expected}, "
                                           f"все определения в топ-20 {all_hits} ↔ {expected_all}.")
        for budget, metrics in measured.items():
            all_recall, physical_recall, complete, entries, chars, trimmed = zip(*metrics)
            stats.append(f"| {mode} | {budget or 'без лимита'} | {mean(all_recall):.1%} | "
                         f"{mean(physical_recall):.1%} | {sum(complete)}/20 | {sizes(entries)} | "
                         f"{sizes(chars)} | {sum(trimmed)} ({sum(v > 0 for v in trimmed)}/20) |")

        p43 = reference["lean"]["dev/20"][label]
        _, phys_scores, complete, entries, _, _ = zip(*measured[None])
        comparisons.append(f"| {mode} | {mean(top_phys):.1%} / {p43['recall_k']:.1f}% | "
                           f"{mean(phys_scores):.1%} / {p43['plus_graph']:.1f}% | "
                           f"{mean(complete):.1%} / {p43['all_found_graph']:.1f}% | "
                           f"{median(entries):g} / {p43['median_size']:g} |")
    comparison_note = ("По всем 20 задачам в обоих режимах совпали размер контекста до обрезки, "
                       "попадания в топ-20 для обоих эталонов и попадания после добора для физических целей."
                       if not differences else "\n".join(differences))
    lines = [
        "# P38. Контекст для переводчика Lean 4",
        "",
        "20 задач из dev-экспорта P15, описания и прямые `type_deps` из дампа Lean. "
        "Эталон «все» включает `def`, `structure`, `inductive`, `opaque`; "
        "эталон «физ.» ограничен PhysLib/PhysLean. Recall усреднён по задачам. Целевых теорем в контекстах 0.",
        "",
        "| Поиск | Лимит, симв. | Recall все | Recall физ. | Все физ. цели | Записи min / med / max | "
        "Символы min / med / max | Обрезано записей (задач) |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
        *stats,
        "",
        "## Сверка с P43",
        "",
        "| Поиск | Recall топ-20 | Recall с добором | Все физ. цели | Медиана записей |",
        "|---|---:|---:|---:|---:|",
        *comparisons,
        "",
        f"В каждой ячейке P38 / P43 для dev и физического эталона. {comparison_note}",
        "В Р16 указаны 56,3% и 63,8% после добора на 2 772 библиотечных запросах с непустым "
        "физическим эталоном. Здесь измерены 20 dev-задач. P43 не применял лимит символов.",
        "",
        "## Запуск",
        "",
        "```bash",
        "python3 -B p38.py input.jsonl output.jsonl",
        "python3 -B p38.py input.jsonl output.jsonl --mode embeddings --max-chars 12000",
        "OPENBLAS_NUM_THREADS=1 python3 -B evaluate_dev.py",
        "```",
        "",
        "Для BM25 подходят произвольные описания. В режиме embeddings укажите в `id` имя декларации "
        "из манифеста P43 или `d01`–`d20` для dev. После маскирования текст должен совпасть с описанием "
        "из дампа, использованным для вектора. При отсутствии вектора или совпадения выходная строка "
        "содержит пустой контекст и причину в `counts.query`.",
        "",
        "Лимит измеряет добавленный к сообщению блок `build_prompt`, включая заголовок, "
        "переносы строк, имена, типы и docstrings. Сохраняется префикс целых объявлений, "
        "ранг сквозной, с 1. Адаптер графа принимает функцию `neighbors(name)`. "
        "По умолчанию используются рёбра P43 из дампа Lean по правилам P27, "
        "с исключением 300 самых частых зависимостей при построении графа.",
        "",
        f"Счётчики подготовки корпуса, индекса и рёбер: `{json.dumps(counts, ensure_ascii=False)}`.",
    ]
    (HERE / "REPORT.md").write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
