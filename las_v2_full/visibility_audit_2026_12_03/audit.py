#!/usr/bin/env python3
"""Reproduce and classify gold edges excluded by the dev visibility heuristic."""
import collections
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "tools"))
from las_graph_v2 import lean_deps, load_decls, resolver  # noqa: E402

D = ROOT / "thesis/agent_formalized_tasks/las_v2"
rows, _ = load_decls(D / "dataset/decls_physlib_89365c8.jsonl.gz")
idx = {r["name"]: i for i, r in enumerate(rows)}
lt, lv = lean_deps(rows, resolver(idx))
mods = [r["module"] for r in rows]
inst = {i for i, r in enumerate(rows) if r["kind"] == "instance"}
hashes = {m: int(hashlib.md5(m.encode()).hexdigest(), 16) for m in set(mods)}
src = ROOT / "external/physkg_v3/physlib"
imports = {}
for path in src.rglob("*.lean"):
    module = ".".join(path.relative_to(src).with_suffix("").parts)
    imports[module] = re.findall(
        r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(Physlib[\w.]*)",
        path.read_text(errors="replace"), re.M)

closures = {}


def closure(module):
    if module not in closures:
        seen, stack = set(), [module]
        while stack:
            for imported in imports.get(stack.pop(), ()):
                if imported not in seen:
                    seen.add(imported)
                    stack.append(imported)
        closures[module] = seen
    return closures[module]


def main():
    records = []
    counts = collections.Counter()
    for t, theorem in enumerate(rows):
        module = mods[t]
        h = hashes[module]
        if theorem["kind"] != "theorem" or h % 5 == 0 or (h // 5) % 5 != 0:
            continue
        gold = lv[t] - lt[t] - inst
        counts["gold_all"] += len(gold)
        for i in sorted(gold):
            target = rows[i]
            if i == t:
                reason = "self"
            elif mods[i] == module:
                if (target["line"] or 0) < (theorem["line"] or 0):
                    counts["gold_visible"] += 1
                    continue
                reason = "same_line" if target["line"] == theorem["line"] else "later_or_missing_line"
            elif mods[i] not in closure(module):
                reason = "module_not_imported"
            else:
                counts["gold_visible"] += 1
                continue
            records.append({"theorem": theorem["name"], "theorem_module": module,
                            "theorem_line": theorem["line"], "target": target["name"],
                            "target_module": mods[i], "target_line": target["line"],
                            "reason": reason})
            counts[reason] += 1
    report = {"counts": dict(counts), "records": records}
    assert counts["gold_all"] == 5074 and counts["gold_visible"] == 5061
    assert len(records) == 13
    out = Path(__file__).with_name("results.json")
    out.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(report["counts"], ensure_ascii=False))


if __name__ == "__main__":
    main()
