"""Select P50 tasks and package P45 generation with P47's four-way split."""
import argparse
from collections import Counter, defaultdict
import importlib.util
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
BLOCKS = HERE.parent
OUT = HERE / 'out'
ARMS = ('plain', 'vars')


def load(relative):
    path = BLOCKS / relative
    spec = importlib.util.spec_from_file_location(path.parent.name + '_' + path.stem, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


sys.dont_write_bytecode = True
sys.path.insert(0, str(BLOCKS / 'p11'))
import p11
from stepfun.make import seed_for

p47 = load('p47/build.py')
write = p47.write_json


def description(row):
    return ' '.join(row['docstring'].split()).casefold()


def select(source, reviews, size=40):
    rng = random.Random(0)
    mandatory = {r['id'] for r in reviews if r['verdict'] == 'self_contained'}
    if not mandatory <= {r['id'] for r in source}:
        raise ValueError('Missing reviewed task in main set')
    seen, selected, duplicates = set(), [], []
    areas = defaultdict(list)
    shuffled = sorted(source, key=lambda r: r['id'])
    rng.shuffle(shuffled)
    for row in sorted(shuffled, key=lambda r: r['id'] not in mandatory):
        key = description(row)
        if key in seen:
            duplicates.append(row['id'])
            continue
        seen.add(key)
        if row['id'] in mandatory:
            selected.append({**row, 'self_contained': True})
        else:
            areas[row['area']].append({**row, 'self_contained': False})
    counts = Counter(r['area'] for r in selected)
    while len(selected) < size:
        area = min(sorted(a for a in areas if areas[a]), key=counts.__getitem__)
        selected.append(areas[area].pop())
        counts[area] += 1
    rng.shuffle(selected)
    return selected, dict(received=len(source), selected=len(selected), not_selected=len(source) - len(selected),
                          duplicate_descriptions=duplicates, self_reviewed=len(mandatory),
                          self_selected=sum(r['self_contained'] for r in selected),
                          self_duplicate=sorted(mandatory.intersection(duplicates)), areas=counts)


def load_selection():
    return select(*(p11.read_jsonl(BLOCKS / 'p49' / f'{name}.jsonl')
                    for name in ('tasks_v2_main', 'review_verdicts')))


def compile_binders(tasks, lean, env, modules=('Physlib',), output=OUT):
    imports = '\n'.join(f'import {module}' for module in modules)
    source = output / 'Vars.lean'
    for row in tasks:
        if not re.fullmatch(r"[\w']+(?:\.[\w']+)*", row['name']):
            raise ValueError(f"Invalid declaration name: {row['name']}")
    source.write_text(imports + '\n' + (HERE / 'Binders.lean').read_text() + '\n' +
                      '\n'.join(f"#p50_binders {r['name']}" for r in tasks) + '\n')
    proc = subprocess.run([str(lean), '--json', str(source)], cwd=HERE, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=180)
    (output / 'binders.log').write_text(proc.stdout)
    if proc.returncode:
        raise RuntimeError('Binder extraction failed. See binders.log.')
    records = [json.loads(msg['data'].removeprefix('P50_BINDERS '))
               for line in proc.stdout.splitlines() if line.startswith('{')
               for msg in [json.loads(line)] if msg['data'].startswith('P50_BINDERS ')]
    if [r['name'] for r in records] != [r['name'] for r in tasks]:
        raise ValueError('Binder extraction did not cover all tasks')
    return {r['name']: r for r in records}


def normalize(value):
    return ' '.join(value.split())


def leak(value, name, withheld):
    stem = re.escape(name.rsplit('.', 1)[-1])
    return bool(re.search(rf'(?<![\w\']){stem}(?![\w\'])', value)
                or any(normalize(term) in normalize(value) for term in withheld if normalize(term)))


def prompts(tasks, binders):
    data, omitted = {}, 0
    for task in tasks:
        doc, name = task['docstring'], task['name']
        record = binders[name]
        withheld = [*record['withheld'], task['lean_type']]
        if leak(doc, name, withheld):
            raise ValueError(f'Printed reference text or name in description for {name}')
        safe = [decl for decl in record['vars'] if not leak(decl, name, withheld)]
        omitted += record['omitted'] + len(record['vars']) - len(safe)
        data[task['id']] = {'plain': {'docstring': doc, 'context': []},
                            'vars': {'docstring': doc, 'context': [], 'variables': safe}}
    return data, omitted


def package(tasks, contexts, out=OUT):
    shared, baseline, metadata = p47.load_variant('header')
    # Keep P45 rendering and sampling, add only the variable declarations.
    marker = '    problem.extend(header_lines(prompt))'
    if shared.count(marker) != 1:
        raise ValueError('P45 prompt renderer changed')
    shared = shared.replace(marker, marker + '''
    if prompt.get("variables"):
        problem.extend(["Variable and instance declarations:", *prompt["variables"]])''')
    runtime = (BLOCKS / 'p47/runtime.py').read_text()
    meta = baseline['meta']
    if meta['generation_params']['max_new_tokens'] != 6144:
        raise ValueError('Unexpected P45 token limit')
    metadata['enable_internet'] = True  # модель закреплённой ревизии качается на Kaggle, как в P45
    manifest, plan = {}, []
    for arm in ARMS:
        rows = [dict(id=f'p50-{i:02d}-{arm}-a1', task_id=r['id'], round=1, attempt=1, arm=arm)
                for i, r in enumerate(tasks, 1)]
        arm_contexts = {r['id']: contexts[r['id']][arm] for r in tasks}
        for row in rows:
            row['prompt_id'] = p11.digest({**row, 'prompt': arm_contexts[row['task_id']]})
        data = dict(prompts=rows, contexts=arm_contexts, meta={**meta, 'variant': arm,
                    'seeds': {r['id']: seed_for(r) for r in rows}})
        ordered, parts = p47.split(data, parts=4, screen=True)
        shards = {}
        for i, part in enumerate(parts, 1):
            slug = f'p50-{arm}-{i}of4'
            payload = p47.payload(data, part)
            # Task IDs in P49 contain the answer's theorem name. Keep lineage only in the local plan.
            for row in payload['rows']:
                del row['task_id']
            # Only the output guard moves to P50. Partitioning and package format are from P47.
            p47.HERE = HERE
            p47.package(out / 'shards', slug, shared + runtime, payload, metadata, batch=1)
            shards[slug] = {r['id']: r['prompt_id'] for r in part}
        manifest[arm] = dict(order=[r['id'] for r in ordered], shards=shards)
        plan.extend(ordered)
    write(out / 'plan.json', plan)
    write(out / 'shards/manifest.json', manifest)
    return plan


if __name__ == '__main__':
    argparse.ArgumentParser(description=__doc__).parse_args()
    tasks, counters = load_selection()
    OUT.mkdir(exist_ok=True)
    write(OUT / 'tasks.json', tasks)
    write(OUT / 'selection.json', counters)
    print(json.dumps(counters, ensure_ascii=False))
