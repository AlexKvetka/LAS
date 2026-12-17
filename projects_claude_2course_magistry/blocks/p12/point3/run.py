#!/usr/bin/env python3
"""Пункт 3 приёмки (ТЗ Ивана): протокол p4a без изменений, граф ec25441.
Три варианта: все рёбра, без unique_visible, без unique_visible и short_name."""
import hashlib, json, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[1] / 'p4a'))
import evaluate as p4a  # noqa: E402

SOURCE = HERE.parents[2] / 'zones/3_search/data/graph_visible_ec25441.json'
VARIANTS = {
    'all': lambda e: True,
    'no_unique': lambda e: e['resolution'] != 'unique_visible',
    'no_unique_no_short': lambda e: e['resolution'] != 'unique_visible' and 'short_name' not in e['flags'],
}

graph = json.loads(SOURCE.read_bytes())
for name, keep in VARIANTS.items():
    edges = [e for e in graph['edges'] if keep(e)]
    print(f'== {name}: edges received {len(graph["edges"])}, accepted {len(edges)}', flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'graph.json'
        path.write_text(json.dumps({'nodes': graph['nodes'], 'edges': edges}))
        p4a.GRAPH, p4a.GRAPH_SHA256 = path, hashlib.sha256(path.read_bytes()).hexdigest()
        p4a.HERE = HERE  # results.json пишется сюда, не в p4a
        p4a.main()
    result = json.loads((HERE / 'results.json').read_text())
    result.update(variant=name, edges_accepted=len(edges), source_sha256=hashlib.sha256(SOURCE.read_bytes()).hexdigest())
    (HERE / f'results_{name}.json').write_text(json.dumps(result, indent=2) + '\n')
    (HERE / 'results.json').unlink()
