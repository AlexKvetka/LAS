"""Reproduce the E1 direct-dependency manifest from the frozen P49/P11/P30 inputs."""

from collections import defaultdict, deque
import gzip
import hashlib
import json
from pathlib import Path
import re

from rules import type_key

HERE = Path(__file__).resolve().parent
REV = '6231fbba670fa335efaf285c327cf518cda59e40'
INPUTS = {
    'tasks': (HERE / 'tasks_v2_main.jsonl', '327cdc1fd96fe43a43283ba79c747d8fba27dc3bd0cb74542f05ec510b5cce0b'),
    'dump': (HERE.parent / 'p11/corpus/out/decls.jsonl.gz', 'fbccef6ffb1e3eea61e24c9767522b4b129f90a99a6c7ec38447cadbf5aa6e59'),
    'split': (HERE.parent / 'p30/splits.json', '923452059ac5742daae0330cef81f1a1ee7ef5297ae43a0ad66f518ed34fda1b'),
}


def frozen_index():
    for path, digest in INPUTS.values():
        with path.open('rb') as stream:
            hasher = hashlib.sha256()
            for block in iter(lambda: stream.read(1024 * 1024), b''):
                hasher.update(block)
            if hasher.hexdigest() != digest:
                raise ValueError(f'Input fingerprint mismatch: {path}')
    split = json.loads(INPUTS['split'][0].read_bytes())
    allowed = set(split['train'] + split['validation'])
    if len(allowed) != 476 or allowed.intersection(split['test']):
        raise ValueError('Invalid split')
    allowed_bytes = {module.encode() for module in allowed}
    field = re.compile(rb',"module":"([^"]+)","name":')
    index = {}
    with gzip.open(INPUTS['dump'][0], 'rb') as stream:
        for line in stream:
            match = field.search(line)
            if not match:
                raise ValueError('Unknown dump format')
            if match[1] not in allowed_bytes:
                continue
            row = json.loads(line)
            if row['module'] not in allowed or row['name'] in index:
                raise ValueError('Invalid declaration')
            index[row['name']] = row
    if len(index) != 9429:
        raise ValueError('Wrong index size')
    return index


def select(tasks, index):
    targets = {task['name'] for task in tasks}
    patterns = {type_key(task['lean_type']) for task in tasks}
    blocked = {name for name, row in index.items() if type_key(row['type']) in patterns}
    reverse = defaultdict(set)
    for name, row in index.items():
        for dep in set(row['value_deps']) | set(row['type_deps']):
            reverse[dep].add(name)
    queue = deque(blocked)
    while queue:
        for name in reverse[queue.popleft()] - blocked:
            blocked.add(name)
            queue.append(name)
    rows = []
    for task in tasks:
        target = index[task['name']]
        if (target['module'], target['file'], target['type']) != (task['module'], task['file'], task['lean_type']):
            raise ValueError(f"Target mismatch: {task['id']}")
        objects, omitted = [], {}
        for dep in sorted(set(target['type_deps'])):
            obj = index.get(dep)
            if not obj:
                omitted[dep] = 'outside_index'
            elif dep in blocked:
                omitted[dep] = 'reference_or_dependent'
            elif obj['is_theorem'] or obj['kind'] not in {'def', 'inductive', 'structure', 'opaque'}:
                omitted[dep] = 'kind'
            else:
                objects.append({k: obj[k] for k in ('name', 'type', 'module', 'file', 'line', 'kind')})
        rows.append({'task_id': task['id'], 'objects': objects, 'excluded': omitted})
    return rows, blocked - targets


def lean_audit(tasks, rows, index, lean, libraries):
    import os
    import subprocess
    from tempfile import TemporaryDirectory

    split = json.loads(INPUTS['split'][0].read_bytes())
    allowed = split['train'] + split['validation']
    objects = {o['name']: o for r in rows for o in r['objects']}
    modules = {t['module'] for t in tasks} | {o['module'] for o in objects.values()}
    available = {m for m in modules if any((p / Path(*m.split('.')).with_suffix('.olean')).is_file()
                                           for p in libraries)}
    names = sorted(n for n, o in objects.items() if o['module'] in available)
    targets = [t['name'] for t in tasks]
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if 'version 4.35.0,' not in version:
        raise ValueError(f'Unexpected Lean version: {version}')
    command = ' '.join((prefix + ' ' + json.dumps(' '.join(data), ensure_ascii=False))
                       for prefix, data in [('#e1audit', sorted(allowed)), ('targets', targets), ('objects', names)])
    source = ''.join(f'import {m}\n' for m in sorted(available))
    source += (HERE / 'AuditGold.lean').read_text() + '\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n' + command
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / 'Run.lean'
        path.write_text(source)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libraries)))
        proc = subprocess.run([lean, '-j1', path], env=env, text=True, capture_output=True, check=False)
        if proc.returncode:
            raise ValueError(f'Lean audit failed: {(proc.stdout + proc.stderr)[-3000:]}')
    evidence = defaultdict(dict)
    for line in proc.stdout.splitlines():
        if line.startswith('E1_'):
            kind, data = line.split(' ', 1)
            name, *values = json.loads(data)
            evidence[kind][name] = values
    if set(evidence['E1_OBJECT']) != set(names) or set(evidence['E1_ALIAS']) != set(targets):
        raise ValueError('Incomplete Lean verification output')
    for n, (module, deps) in evidence['E1_TARGET'].items():
        if module != index[n]['module'] or set(deps) != set(index[n]['type_deps']):
            raise ValueError(f'Lean target declaration differs from dump: {n}')
    for n, (reason, module, signature) in evidence['E1_OBJECT'].items():
        if module != objects[n]['module'] or signature != objects[n]['type']:
            evidence['E1_OBJECT'][n][0] = 'lean_signature_or_module_mismatch'
    return version, evidence


def load_evidence(evidence_dir):
    version = (evidence_dir / 'version.txt').read_text(encoding='utf-8').strip()
    if 'version 4.35.0,' not in version:
        raise ValueError(f'Unexpected Lean version: {version}')
    evidence = json.loads((evidence_dir / 'evidence.json').read_text(encoding='utf-8'))
    required = {'E1_OBJECT', 'E1_ALIAS', 'E1_TARGET'}
    if set(evidence) != required or not all(isinstance(evidence[k], dict) for k in required):
        raise ValueError('Malformed evidence.json')
    return version, evidence


def publish_gold(output, lean, libraries, evidence_dir=None):
    from prepare_e1 import Messages, build_prompt, p11, prepare
    from rules import IDENT

    index = frozen_index()
    tasks = [json.loads(line) for line in INPUTS['tasks'][0].read_bytes().splitlines()]
    prepare(output)
    rows, dependent = select(tasks, index)
    if evidence_dir is not None:
        version, evidence = load_evidence(Path(evidence_dir))
    else:
        version, evidence = lean_audit(tasks, rows, index, lean, libraries)
    key = p11.read_json(output / 'evaluator/key.json')['requests']
    blind_ids = {data['task_id']: request_id for request_id, data in key.items()}
    empty = {r['id']: r for r in p11.read_jsonl(output / 'model/empty.jsonl')}
    controls = p11.read_json(HERE / 'e0_controls_local.json')
    expected_controls = {t['id'] + suffix for t in tasks for suffix in (':same', ':other')}
    if (controls['physlib_commit'] != REV or controls['input_sha256'] != INPUTS['tasks'][1]
            or controls['lean'] != version or len(controls['controls']) != 168
            or {r['id'] for r in controls['controls']} != expected_controls
            or not all(r['control_ok'] for r in controls['controls'])):
        raise ValueError('E0 control set mismatch')
    aliases = {a for values in evidence['E1_ALIAS'].values() for a in values[0]}
    forbidden = aliases | {t['name'] for t in tasks}
    suffixes = {n.rsplit('.', 1)[-1] for n in forbidden}
    references = [t['lean_type'] for t in tasks]
    gold = {}
    for task, row in zip(tasks, rows):
        n = task['name']
        blind = blind_ids[task['id']]
        row.update(request_id=blind, step_id='source:p49-main/' + blind)
        selected = []
        for obj in row['objects']:
            name = obj['name']
            info = evidence['E1_OBJECT'].get(name)
            reason = info[0] if info else 'missing_lean_module'
            if n not in evidence['E1_TARGET']:
                reason = 'target_module_unavailable'
            if reason != 'ok':
                row['excluded'][name] = reason
                continue
            signature = name + ' : ' + obj['type']
            obj.update(object_id=f'physlib@{REV}:{name}', edge='type_deps', rank=len(selected) + 1,
                       signature_sha256=hashlib.sha256(signature.encode()).hexdigest())
            selected.append(obj)
        row['objects'] = selected
        row['status'] = 'ready' if selected else 'skip'
        if not selected:
            row['reason'] = ('target_module_unavailable' if n not in evidence['E1_TARGET']
                             else 'no_verified_direct_context')
        context = [dict(name=o['name'], type=o['type'], docstring='') for o in selected]
        blind_request = empty[blind]
        row['request_sha256'] = {}
        for variant in ('empty', 'gold'):
            collector = Messages()
            build_prompt(collector, dict(docstring=task['docstring'], context=context if variant == 'gold' else []))
            request = {'id': blind, 'messages': collector.value}
            if variant == 'empty' and request != blind_request:
                raise ValueError(f'Empty template drift: {blind}')
            line = p11.json_text(request)
            for msg in collector.value:
                scan = msg['content']
                if task['id'] == 'p49:deriv_fderiv_apply_comm':
                    scan = scan.replace('Claim to formalize: ' + task['docstring'],
                                        'Claim to formalize: ' + task['docstring'].replace('commute.', ''), 1)
                if (any(part in suffixes for token in re.findall(IDENT, scan) for part in token.split('.'))
                        or any(ref in scan for ref in references)):
                    raise ValueError(f'Reference in {variant} request: {blind}')
            row['request_sha256'][variant] = hashlib.sha256((line + '\n').encode()).hexdigest()
            if variant == 'gold':
                gold[blind] = line
    manifest = dict(rule_version='e1-direct-lean-v1', physlib_commit=REV, lean=version,
                    input_sha256={k: v[1] for k, v in INPUTS.items()}, allowed_declarations=len(index),
                    reverse_closure_non_targets=len(dependent), lean_verified_targets=len(evidence['E1_TARGET']),
                    aliases=sorted(aliases), request_hash_encoding='UTF-8 JSONL including newline',
                    objects_sorted_by='name', tasks=rows)
    p11.publish_json(output / 'evaluator/gold_manifest.json', manifest)
    p11.publish(output / 'model/gold.jsonl', ''.join(gold[i] + '\n' for i in sorted(gold)))
    print(f'{len(rows)} manifest rows, {len(gold)} gold requests, {sum(bool(r["objects"]) for r in rows)} with context, {sum(len(r["objects"]) for r in rows)} inclusions')


if __name__ == '__main__':
    import argparse
    import os

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--lean', type=Path, default=None)
    parser.add_argument('--lean-path', default=os.environ.get('LEAN_PATH', ''))
    parser.add_argument('--evidence', type=Path, default=None,
                        help='Directory with evidence.json + version.txt from a completed Lean audit; '
                             'skips the local lean run')
    options = parser.parse_args()
    if options.evidence is None and options.lean is None:
        parser.error('--lean is required unless --evidence is given')
    publish_gold(options.output, options.lean, [Path(p) for p in options.lean_path.split(os.pathsep) if p],
                 evidence_dir=options.evidence)
