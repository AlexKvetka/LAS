#!/usr/bin/env python3
"""Факты по готовым тикетам LAS (аналог record_actuals.py, но пишет в НАШ actuals_v2.jsonl, planner data/ не трогаем).
Окна [start,end] = git-коммиты (end = коммит результата; start = ОЦЕНКА: предыдущий связанный коммит/постановка). ai_min = сумма пауз<=10 мин по событиям транскриптов (main+subagents) в окне.
Оценка планировщика считается по struct_actual (ретро, НЕ предсказание): калибровка планировщика на этом проекте при известном объёме."""
import sys, os, json, glob, datetime as dt
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.expanduser('~/claude_delivery_planner/tools'))
import planlib as L
ts = lambda s: dt.datetime.fromisoformat(s.replace('Z', '+00:00')).timestamp()
ROOT = os.path.expanduser('~/.claude-f7/projects/-home-arapus-claude-2course-magistry')
KMAP = {'Edit':'edits','Write':'edits','NotebookEdit':'edits','Bash':'bash','WebSearch':'web','WebFetch':'web','Agent':'agent','Task':'agent','Read':'reads','Grep':'reads','Glob':'reads'}
def measure(a, b):
    ev, st = [], dict(edits=0, bash=0, reads=0, web=0, agent=0)
    for f in glob.glob(ROOT + '/**/*.jsonl', recursive=True):
        if os.path.getmtime(f) < a: continue
        for l in open(f, errors='ignore'):
            try: d = json.loads(l); t = ts(d['timestamp'])
            except Exception: continue
            if not (a <= t <= b): continue
            ev.append(t)
            c = (d.get('message') or {}).get('content')
            if d.get('type') == 'assistant' and isinstance(c, list):
                for x in c:
                    if isinstance(x, dict) and x.get('type') == 'tool_use' and x.get('name') in KMAP: st[KMAP[x['name']]] += 1
    ev.sort(); return round(sum(y - x for x, y in zip(ev, ev[1:]) if y - x <= 600) / 60, 1), st
# (id, описание, start_epoch(оценка), end_epoch(коммит), коммит, executor)
W = [('LAS-034','G9/G10 + словарь конвенций',1795138659,1795139494,'a3d0233','claude-worker'),
     ('LAS-025/026','las_symbols: таблица символов+концепты',1795131134,1795139149,'8a83736','claude-worker'),
     ('LAS-036/037/038','Codex: код+тесты, LAS-038 25983 тройки',1795138659,1795140516,'7b52530','codex'),
     ('LAS-042','воронка потерь las_funnel',1795140516,1795140784,'fe5dfb6','claude-worker'),
     ('LAS-043','las_exec исполняемая семантика',1795140784,1795141032,'220c1f8','claude-worker'),
     ('LAS-045','оркестратор B7 + политика вердикта',1795141032,1795141405,'c1cb39f','claude-worker'),
     ('LAS-047','библиотека идиом 32',1795141405,1795142987,'3d1012c','claude-worker')]
out = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'actuals_v2.jsonl'), 'w')
for i, desc, a, b, c, ex in W:
    ai, st = measure(a, b); st = {k: v for k, v in st.items() if v}
    e = L.estimate(dict(struct=st, executor='codex' if ex == 'codex' else 'claude', confidence='med')) if sum(st.values()) else None
    row = dict(id=i, desc=desc, commit=c, wall_min=round((b - a) / 60, 1), ai_min=ai, struct_actual=st, est_p50_retro=round(e['p50'], 1) if e else None, est_p80_retro=round(e['p80'], 1) if e else None,
               hit_p80=(ai <= e['p80']) if e else None, start_is_estimate=True, window_note='окно = оценка по git (старт не зафиксирован); транскрипты main+subagents; параллельные воркеры смешаны в окне -> ai_min ВЕРХНЯЯ граница суммы', basis='retro_oracle_volume')
    out.write(json.dumps(row, ensure_ascii=False) + '\n'); print(json.dumps(row, ensure_ascii=False))
