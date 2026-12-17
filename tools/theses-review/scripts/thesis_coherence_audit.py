#!/usr/bin/env python3
"""Связность предложений и структурное сходство с эталоном (Голубев).

Метрики связности (числа, не мнения):
  cohesion_adj   — средняя косинусная близость соседних предложений (TF-IDF, слова >=4 букв)
  cohesion_par   — средняя близость предложения к центроиду своего абзаца
  overlap_adj    — доля соседних пар, делёжщих >=1 содержательное слово
  len_mean       — средняя длина предложения (слова)
  len_cv         — вариация длины предложений (CV)
  semicolon_rate — точки с запятой на 100 предложений

Структурный чек-лист сравнивает секции эталона и целевого текста.
"""
from __future__ import annotations
import argparse, json, math, re, sys
from pathlib import Path

WORD = re.compile(r'[a-zA-Zа-яА-ЯёЁ][a-zA-Zа-яА-ЯёЁ-]{3,}')

def tokenize(sentence: str):
    return [w.lower() for w in WORD.findall(sentence)]

def split_sentences(text: str):
    text = re.sub(r'\s+', ' ', text)
    parts = re.split(r'(?<=[.!?…])\s+(?=[А-ЯЁA-Z])', text)
    return [p.strip() for p in parts if len(tokenize(p)) >= 3]

def paragraphs(text: str):
    return [re.sub(r'\s+', ' ', p).strip() for p in text.split('\n\n') if p.strip()]

def prose_lines(lines, skip_refs=True):
    """Выкидываем таблицы, шапки, формулы, литературу; оставляем прозу."""
    out, in_refs, in_table, in_style = [], False, False, False
    for ln in lines:
        s = ln.strip()
        if not s:
            continue
        if s.lower().startswith('<style'):
            in_style = True
            continue
        if in_style:
            if s.lower().startswith('</style'):
                in_style = False
            continue
        if re.match(r'^(Литература|References)$', s, re.I):
            in_refs = True
            continue
        if in_refs and skip_refs:
            continue
        if s.startswith('|') or re.match(r'^\|?-[-| ]+-\|?$', s):
            continue
        if re.match(r'^(УДК|UDC)', s):
            continue
        if re.match(r'^https?://', s):
            continue
        if re.match(r'^(рис\.|табл\.|таблица|fig\.|table)', s, re.I):
            continue
        out.append(s)
    return out

def tfidf_cos_metrics(sentences):
    toks = [tokenize(s) for s in sentences]
    if len(sentences) < 2:
        return None
    df = {}
    for t in toks:
        for w in set(t):
            df[w] = df.get(w, 0) + 1
    n = len(sentences)
    def vec(t):
        v = {}
        for w in t:
            v[w] = v.get(w, 0) + 1
        for w in v:
            v[w] = (1 + math.log(v[w])) * math.log(1 + n / df[w])
        norm = math.sqrt(sum(x * x for x in v.values())) or 1.0
        return {w: x / norm for w, x in v.items()}
    vecs = [vec(t) for t in toks]
    def cos(a, b):
        small, big = (a, b) if len(a) <= len(b) else (b, a)
        return sum(x * big.get(w, 0.0) for w, x in small.items())
    adj = [cos(vecs[i], vecs[i + 1]) for i in range(n - 1)]
    return adj, vecs, cos

def coherence_report(text: str, label: str):
    lines = text.splitlines()
    prose = prose_lines(lines)
    joined = ' '.join(prose)
    sentences = split_sentences(joined)
    res = {'label': label, 'sentences': len(sentences)}
    if len(sentences) < 5:
        return res
    lengths = [len(tokenize(s)) for s in sentences]
    res['len_mean'] = round(sum(lengths) / len(lengths), 1)
    mu = res['len_mean']
    res['len_cv'] = round(math.sqrt(sum((x - mu) ** 2 for x in lengths) / len(lengths)) / mu, 2)
    res['semicolon_rate'] = round(joined.count(';') / len(sentences) * 100, 1)
    adj, vecs, cos = tfidf_cos_metrics(sentences)
    res['cohesion_adj'] = round(sum(adj) / len(adj), 3)
    # перекрытие соседей содержательными словами
    toks = [set(tokenize(s)) for s in sentences]
    shared = sum(1 for i in range(len(toks) - 1) if toks[i] & toks[i + 1])
    res['overlap_adj'] = round(shared / (len(toks) - 1), 3)
    # связность внутри абзацев: близость к центроиду абзаца
    par_sims = []
    for par in paragraphs(joined):
        ps = split_sentences(par)
        if len(ps) < 2:
            continue
        adj2, vecs2, cos2 = tfidf_cos_metrics(ps)
        if not vecs2:
            continue
        centroid = {}
        for v in vecs2:
            for w, x in v.items():
                centroid[w] = centroid.get(w, 0) + x / len(vecs2)
        norm = math.sqrt(sum(x * x for x in centroid.values())) or 1.0
        centroid = {w: x / norm for w, x in centroid.items()}
        par_sims.extend(cos2(v, centroid) for v in vecs2)
    res['cohesion_par'] = round(sum(par_sims) / len(par_sims), 3) if par_sims else None
    return res

STRUCTURE = [
    ('УДК', r'^УДК'),
    ('Название', None),
    ('Авторы и аффилиации', None),
    ('Аннотация: постановка проблемы', r'Постановка проблемы'),
    ('Аннотация: цель', r'^\s*Цель'),
    ('Аннотация: результаты', r'^\s*Результаты'),
    ('Аннотация: практическая значимость', r'Практическая значимость'),
    ('Ключевые слова', r'Ключевые слова'),
    ('Введение', r'^Введение'),
    ('Нумерованные разделы', r'^\s*1\.\s'),
    ('Заключение', r'Заключение'),
    ('Литература', r'^(Литература|References)'),
    ('Английский блок', r'^Abstract'),
]

def structure_check(text: str, path: str):
    found = {}
    raw = Path(path).read_text(encoding='utf-8').splitlines()
    plain = re.sub(r'\*\*|__', '', '\n'.join(raw))
    plain = re.sub(r'^#+\s*', '', plain, flags=re.M)
    lines = plain.splitlines()
    for name, pat in STRUCTURE:
        if pat is None:
            continue
        found[name] = any(re.search(pat, ln) for ln in lines)
    # название/авторы — первая строка после УДК
    head = '\n'.join(lines[:12])
    found['Название'] = len(lines) > 2 and len(lines[1].strip()) > 10
    found['Авторы и аффилиации'] = bool(re.search(r'@|институт|МФТИ|Moscow Institute', head, re.I))
    return found

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--gold', default='reports/las_theses_vas_2026-12-16/golubev_template.txt')
    ap.add_argument('--target', default='reports/las_theses_vas_2026-12-16/v7_full.md')
    ap.add_argument('--out', default='reports/las_theses_vas_2026-12-16/golubev_audit/report.json')
    a = ap.parse_args()
    gold_text = Path(a.gold).read_text(encoding='utf-8')
    target_text = Path(a.target).read_text(encoding='utf-8')
    # md -> чистый текст (без разметки)
    target_plain = re.sub(r'\*\*|__', '', target_text)
    target_plain = re.sub(r'^#+\s*', '', target_plain, flags=re.M)
    target_plain = re.sub(r'^>\s?', '', target_plain, flags=re.M)
    gold = coherence_report(gold_text, 'golubev')
    mine = coherence_report(target_plain, 'target')
    structure = {
        'golubev': structure_check(gold_text, a.gold),
        'target': structure_check(target_plain, a.target),
    }
    report = {'coherence': [gold, mine], 'structure': structure}
    out = Path(a.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, ensure_ascii=False, indent=2))
    print(json.dumps(report, ensure_ascii=False, indent=2))

if __name__ == '__main__':
    main()
