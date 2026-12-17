#!/usr/bin/env python3
"""Пакет для слепой рецензии переводов статьи 1: 28 переводов + 8 намеренных искажений.  build_packet.py <packet_dir>"""
import csv, gzip, hashlib, json, re, sys
from pathlib import Path
import yaml

H = Path(__file__).resolve().parent
L = H.parent
cands = {x['step_id']: x['lean_statement'] for x in json.load(open(L / 'e2e/candidates_e2e0.json'))}
_b = yaml.safe_load(open(L / 'e1_splitter/blind_steps.yaml'))
steps = {s['id']: s for s in (_b['steps'] if isinstance(_b, dict) else _b)}
gold = yaml.safe_load(open(L.parent / '20years/v2_steps.yaml'))
gold = {s['id']: s for s in (gold['steps'] if isinstance(gold, dict) else gold)}
decls = {}
for line in gzip.open(L / 'dataset/decls_physlib_89365c8.jsonl.gz', 'rt'):
    r = json.loads(line)
    decls[r['name'].split('.')[-1]] = r
ref = {}
for row in csv.DictReader(open(L / 'e1_splitter/alignment.csv')):
    g = gold.get(row['gold_id'])
    if not g or row['coverage'] not in ('full', 'partial'):
        continue
    for b in re.findall(r'S\d+', row['blind_ids']):
        for name in g.get('lean_decl') or []:
            if name in decls and not re.search(r'counterexample|exists_not', name, re.I):
                ref.setdefault(b, {})[name] = decls[name]


def mutate(step, old, new):
    s = cands[step]
    assert old in s, (step, old)
    return step, s.replace(old, new, 1)


MUTANTS = [
    mutate('S05', '∃ c : ℝ, ∀ H : TwoHiggsDoublet, c ≤ potential P H', '∀ H : TwoHiggsDoublet, ∃ c : ℝ, c ≤ potential P H'),
    mutate('S07', '0 ≤ massTermReduced P k)', 'massTermReduced P k ≤ 0)'),
    mutate('S08', '0 < quarticTermReduced P k ∨ (quarticTermReduced P k = 0 ∧ 0 ≤ massTermReduced P k)', '0 ≤ quarticTermReduced P k'),
    mutate('S27', 'quarticTermReduced P k = 0 → 0 ≤ massTermReduced P k', '0 ≤ massTermReduced P k'),
    mutate('S09', '(∀ k : EuclideanSpace ℝ (Fin 3), ‖k‖ ≤ 1 → 0 < quarticTermReduced P k) →', '(∀ k : EuclideanSpace ℝ (Fin 3), ‖k‖ < 1 → 0 < quarticTermReduced P k) →'),
    mutate('S11', '= -P.η (Sum.inl 0) (Sum.inr a)', '= P.η (Sum.inl 0) (Sum.inr a)'),
    mutate('S31', 'P.ξ (Sum.inl 0) → PotentialIsStable P', 'P.ξ (Sum.inl 0) + 1 → PotentialIsStable P'),
    mutate('S46', '∀ k : EuclideanSpace ℝ (Fin 3), ‖k‖ ≤ 1 → ∃ H : TwoHiggsDoublet, ', '∃ H : TwoHiggsDoublet, ∀ k : EuclideanSpace ℝ (Fin 3), ‖k‖ ≤ 1 → '),
]
items = [(s, c, False) for s, c in cands.items()] + [(s, c, True) for s, c in MUTANTS]
items.sort(key=lambda x: hashlib.md5((x[0] + x[1]).encode()).hexdigest())
packet, key = [], {}
for n, (s, c, mut) in enumerate(items, 1):
    iid = f'I{n:02d}'
    st = steps[s]
    packet.append({'id': iid, 'paper_quote': st['text_span'], 'step_claim': st['claim'], 'step_kind': st['kind'],
                   'implicit_step': st.get('implicit'), 'lean_statement': c,
                   'physlib_related': [{'name': r['name'], 'kind': r['kind'], 'type': r['type'], 'doc': r['docstring']}
                                       for r in ref.get(s, {}).values()]})
    key[iid] = {'step': s, 'mutant': mut}
d = Path(sys.argv[1])
(d / 'items.json').write_text(json.dumps(packet, ensure_ascii=False, indent=1))
pack = re.sub(r'/--(?:(?!-/).)*?(?i:counter|error|incorrect)(?:(?!-/).)*?-/', '/-- (docstring removed) -/', (L / 'e2e/definitions_pack.md').read_text(), flags=re.S)
for p in packet:
    for r in p['physlib_related']:
        if r['doc'] and re.search(r'counter|error|incorrect|false|wrong', r['doc'], re.I):
            r['doc'] = None
(d / 'items.json').write_text(json.dumps(packet, ensure_ascii=False, indent=1))
pack = '\n'.join(l for l in pack.split('\n') if 'Замечание о слепоте' not in l and 'stabilityCounterExample' not in l)
(d / 'definitions_pack.md').write_text(pack)
(H / 'KEY.json').write_text(json.dumps(key, indent=1))
print(len(packet), 'items;', sum(bool(p['physlib_related']) for p in packet), 'with related PhysLib decls')
