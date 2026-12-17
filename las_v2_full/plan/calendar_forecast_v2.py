#!/usr/bin/env python3
"""Календарный прогноз вех LAS поверх Delivery Planner (planlib/policy импортируются ТОЛЬКО на чтение).
Запуск: PYTHONDONTWRITEBYTECODE=1 python3 -B calendar_forecast.py [--drop-goal G4 --drop-id PA7] [--growth 4.3]
Минуты считает planlib (эмпирические квантили + копула, как в plan.py); здесь только перевод минут AI в календарь
по допущениям plan.calendar (ai_hours_per_day, parallel) и проверка источников параметров."""
import sys, os, json, math, random, argparse, datetime as dt
sys.dont_write_bytecode = True
PL = os.path.expanduser('~/claude_delivery_planner/tools'); sys.path.insert(0, PL)
import planlib as L, policy as Pol
from statistics import NormalDist
ap = argparse.ArgumentParser(); ap.add_argument('--drop-goal', action='append', default=[]); ap.add_argument('--drop-id', action='append', default=[])
ap.add_argument('--growth', type=float, default=1.0); ap.add_argument('--n', type=int, default=4000); ap.add_argument('--plan', default=os.path.join(os.path.dirname(os.path.abspath(__file__)), 'las_plan_v2.json'))
a = ap.parse_args(); plan = json.load(open(a.plan)); cal = plan['calendar']; today = dt.date.fromisoformat(cal['today'])
SRC = {'measured', 'probe', 'reference_class', 'derived', 'assumption'}
bad = [(t['id'], p) for t in plan['tickets'] for p in t.get('params', []) if len(p) != 5 or p[3] not in SRC or not p[4]]
assert not bad, f'параметры без источника/ссылки: {bad}'
T, notes, ass = Pol.expand(plan, Pol.default_env())
T = L.swap(T, a.drop_goal, a.drop_id); by = {t['id']: t for t in T}
def anc(i, s=None):
    s = set() if s is None else s
    for d in by[i].get('deps', []):
        if d not in s: s.add(d); anc(d, s)
    return s
ms = {k: v for k, v in plan['milestones'].items() if v['ticket'] in by}
A = {k: anc(v['ticket']) | {v['ticket']} for k, v in ms.items()}
nd = NormalDist(); rng = random.Random(0); order = L.topo(T); res = {k: [] for k in ms}
h50, h20 = cal['ai_hours_per_day']['p50'], cal['ai_hours_per_day']['p20']; sig_h = math.log(h50 / h20) / 0.8416
plo, phi = cal['parallel']['lo'], cal['parallel']['hi']
mult = {t['id']: (2.0 if t.get('confidence', 'low') == 'low' and t.get('unknown_class') else 1.0) for t in T}
for _ in range(a.n):
    sh = rng.gauss(0, 1); h = h50 * math.exp(sig_h * rng.gauss(0, 1)); K = 24.0 / max(h, 0.5); par = rng.uniform(plo, phi); fin = {}; m_of = {}
    for t in order:
        z = math.sqrt(.15) * sh + math.sqrt(.85) * rng.gauss(0, 1); w = L.wait_of(t)
        if t.get('wait_p80') and w > 0 and t['wait_p80'] > w: w = w * math.exp(math.log(t['wait_p80'] / w) / 0.8416 * z)
        if 'ai_dist' in t: d = t['ai_dist']; m = d['p50'] * math.exp(math.log(d['p80'] / d['p50']) / 0.8416 * z) * mult[t['id']]
        else: m = L.quantile_min(L.struct_of(t), nd.cdf(z), blind=t.get('basis') == 'blind', bg=bool(t.get('background')), model=L._model(t)) * mult[t['id']]
        m *= a.growth; m_of[t['id']] = m
        fin[t['id']] = max([fin[x] for x in t.get('deps', [])] + [0]) + m * K + w
    for k, s in A.items():
        work = sum(m_of[i] for i in s) * K / par; res[k].append(min(max(fin[ms[k]['ticket']], work) / 1440.0, 3000.0))
q = lambda v, p: sorted(v)[int(p * (len(v) - 1))]
out = {}
print(f"сценарий: drop_goal={a.drop_goal} drop_id={a.drop_id} growth=x{a.growth}; today={today}; AI-ч/сутки P50 {h50} (P20 {h20}); параллелизм {plo}-{phi} [assumption]")
for k, v in ms.items():
    dl = dt.date.fromisoformat(v['deadline']); d = res[k]; p50, p80 = q(d, .5), q(d, .8); phit = sum(1 for x in d if today + dt.timedelta(days=x) <= dl) / len(d)
    crit = max(((i, 0) for i in A[k]), key=lambda x: 0)
    print(f"{k:22} {len(A[k]):3} тикетов | P50 {today + dt.timedelta(days=p50)} (+{p50:.0f} д) | P80 {today + dt.timedelta(days=p80)} (+{p80:.0f} д) | дедлайн {dl} | P(успеть)={phit:.0%}")
    out[k] = dict(p50_days=round(p50, 1), p80_days=round(p80, 1), p50=str(today + dt.timedelta(days=p50)), p80=str(today + dt.timedelta(days=p80)), deadline=v['deadline'], p_on_time=round(phit, 3), tickets=len(A[k]))
mc = L.monte_carlo(T); print(f"planlib (минуты): работа AI P50 {mc['work_p50']:.0f} / P80 {mc['work_p80']:.0f} мин; крит.путь+ожидания (без перевода в календарь) P50 {mc['critical_p50']:.0f} / P80 {mc['critical_p80']:.0f} мин")
# критический путь по P50 (детерминированно: медианы, ожидания)
def med(t):
    return (t['ai_dist']['p50'] if 'ai_dist' in t else L.estimate(t)['p50'])
for k, v in ms.items():
    fin = {}; prev = {}
    for t in order:
        if t['id'] not in A[k]: continue
        ds = [x for x in t.get('deps', [])]; b = max(ds, key=lambda x: fin[x]) if ds else None
        fin[t['id']] = (fin[b] if b else 0) + med(t) * 24.0 / h50 + L.wait_of(t); prev[t['id']] = b
    e = ms[k]['ticket']; path = []
    while e: path.append(e); e = prev[e]
    print(f"крит. путь {k} (медианы, {fin[ms[k]['ticket']]/1440:.1f} сут): " + ' -> '.join(reversed(path))); out[k]['critical_path'] = list(reversed(path))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'forecast_v2_%s.json' % ('base' if not (a.drop_goal or a.drop_id or a.growth != 1) else 'x'.join(['drop'] * bool(a.drop_goal or a.drop_id) + ['g%s' % a.growth] * (a.growth != 1)))), 'w'), ensure_ascii=False, indent=1)
