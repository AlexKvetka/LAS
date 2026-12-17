#!/usr/bin/env python3
"""Батарея из ~50 метрик: V11 против Голубева. Цель — найти различия."""
from __future__ import annotations
import argparse, json, math, re
from collections import Counter
from pathlib import Path

WORD = re.compile(r'[a-zA-Zа-яА-ЯёЁ0-9][a-zA-Zа-яА-ЯёЁ0-9-]*')
LATINISH = re.compile(r'[A-Za-z]')
ABBR = re.compile(r'\b[A-ZА-ЯЁ][A-ZА-ЯЁ0-9-]{1,}\b')
PR = ['он','она','они','его','её','их','этот','эта','эти','это','такой','такие','который','которая','которые','там','здесь','тогда','свой','своя','свои']
MARKERS = ['поэтому','следовательно','таким образом','однако','при этом','кроме того','во-первых','во-вторых','во-третьих',
 'в результате','в отличие','в частности','значит','итак','так как','по сравнению','например','в настоящей работе',
 'в работе','далее','наконец','вообще','в целом','тем не менее','несмотря','как правило','в свою очередь','с одной стороны','с другой стороны']
FINAL = ['следовательно','итог','таким образом','поэтому','значит','вывод','так что','в итоге','итак']

def clean(path, is_md):
    t = Path(path).read_text(encoding='utf-8')
    if is_md:
        t = re.split(r'^##\s+Литература', t, flags=re.M)[0]
        t = re.split(r'^<div class="eng">', t, flags=re.M)[0]
        t = re.split(r'^---\s*$', t, flags=re.M)[0]
        t = re.sub(r'<style>.*?</style>', '', t, flags=re.S | re.I)
        t = re.sub(r'<div class="titleblock">.*?</div>', '', t, flags=re.S)
        t = re.sub(r'<div class="udc">.*?</div>', '', t, flags=re.S)
        t = re.sub(r'^\$\$.*?\$\$', '', t, flags=re.S | re.M)
        t = re.sub(r'^(Рис\.|Таблица|\|).*', '', t, flags=re.M)
        t = re.sub(r'^\|.*\|$', '', t, flags=re.M)
        t = re.sub(r'^\s*[-:| ]+$', '', t, flags=re.M)
        t = re.sub(r'[*_`>#]', '', t)
        t = re.sub(r'^\d+\.\s+', '', t, flags=re.M)
    else:
        t = re.split(r'^Литература$', t, flags=re.M)[0]
        t = re.sub(r'^УДК.*$', '', t, flags=re.M)
        t = re.sub(r'^(Рис\.|Таблица).*$', '', t, flags=re.M)
        t = re.sub(r'^\S+@\S+$', '', t, flags=re.M)
        t = re.sub(r'^\d+\s*$', '', t, flags=re.M)
    return t

def blocks(t):
    return [re.sub(r'\s+', ' ', b).strip() for b in re.split(r'\n\s*\n', t) if len(WORD.findall(b)) >= 30]

def sents_of(t):
    t = re.sub(r'\s+', ' ', t)
    return [p.strip() for p in re.split(r'(?<=[.!?…])\s+(?=[А-ЯЁA-Z(0-9])', t) if len(WORD.findall(p)) >= 3]

def quant(v, q):
    v = sorted(v)
    return round(v[min(len(v)-1, int(q*len(v)))], 1) if v else 0

def all_metrics(t, label):
    words = WORD.findall(t)
    n = len(words); lower = [w.lower() for w in words]; uniq = set(lower)
    sents = sents_of(t); ns = len(sents)
    pars = blocks(t); np = len(pars)
    lens = [len(WORD.findall(s)) for s in sents]
    wl = [len(w) for w in words]
    per_ns = lambda x: round(x / ns * 100, 1)
    per_n = lambda x: round(x / n * 100, 1)
    M = {}
    # --- A. Лексика ---
    M['A1_avg_word_len'] = round(sum(wl)/n, 2)
    M['A2_heavy_words_11plus_pct'] = per_n(sum(1 for x in wl if x >= 11))
    M['A3_heavy_words_14plus_pct'] = per_n(sum(1 for x in wl if x >= 14))
    M['A4_ttr'] = round(len(uniq)/n, 3)
    M['A5_hapax_pct'] = per_n(sum(1 for w in set(lower) if lower.count(w) == 1))
    M['A6_term_density_latin_digit'] = per_n(sum(1 for w in words if LATINISH.search(w) or any(c.isdigit() for c in w) or any(c.isupper() for c in w[1:])))
    M['A7_abbr_density'] = per_n(len([w for w in words if ABBR.match(w) and any(c.isupper() for c in w[1:])]))
    M['A8_numbers_per_100_words'] = per_n(len(re.findall(r'\d+(?:[.,]\d+)?', t)))
    M['A9_unique_numbers_per_1000'] = round(len(set(re.findall(r'\d+(?:[.,]\d+)?', t)))/n*1000, 1)
    M['A10_russian_words_pct'] = per_n(sum(1 for w in words if re.search(r'[а-яё]', w, re.I)))
    # --- B. Предложения ---
    M['B1_avg_sent_len'] = round(sum(lens)/ns, 1)
    M['B2_sent_len_cv'] = round((sum((x-sum(lens)/ns)**2 for x in lens)/ns)**0.5/(sum(lens)/ns), 2)
    M['B3_sent_q10'] = quant(lens, 0.1); M['B4_sent_q90'] = quant(lens, 0.9)
    M['B5_short_sents_le5_pct'] = per_ns(sum(1 for x in lens if x <= 5))
    M['B6_long_sents_25plus_pct'] = per_ns(sum(1 for x in lens if x >= 25))
    M['B7_questions_per_100'] = per_ns(t.count('?'))
    M['B8_list_start_numbered_pct'] = per_ns(sum(1 for s in sents if re.match(r'^\(?\d\)|^\d\.\s', s)))
    M['B9_words_before_first_stop'] = round(sum(len(WORD.findall(s.split('.')[0])) for s in sents)/ns, 1)
    M['B10_digits_in_sent_pct'] = per_ns(sum(1 for s in sents if re.search(r'\d', s)))
    # --- C. Пунктуация (на 100 предложений, если не указано) ---
    M['C1_semicolons'] = per_ns(t.count(';'))
    M['C2_colons'] = per_ns(t.count(':'))
    M['C3_dashes_em'] = per_ns(t.count('—'))
    M['C4_parens_per_100'] = per_ns(t.count('(')+t.count(')'))
    M['C5_quotes'] = per_ns(t.count('«')+t.count('„')+t.count('"'))
    M['C6_hyphenated_words_pct'] = per_n(sum(1 for w in words if '-' in w))
    M['C7_percent_signs'] = per_ns(t.count('%'))
    M['C8_commas_per_sent'] = round(t.count(',')/ns, 1)
    M['C9_exclamations'] = per_ns(t.count('!'))
    M['C10_ellipsis'] = per_ns(t.count('…')+t.count('...'))
    # --- D. Связность ---
    pr = sum(1 for w in lower if w in PR)
    M['D1_pronouns_per_100'] = per_n(pr)
    M['D2_demos_eto_pct'] = per_n(sum(1 for w in lower if w in ('это','этот','эта','эти','такой','такие')))
    reps = 0
    for s in sents:
        c = Counter(w.lower() for w in WORD.findall(s))
        reps += sum(v-1 for v in c.values() if v > 1)
    M['D3_within_sentence_repeats'] = per_ns(reps)
    tl = t.lower()
    M['D4_markers_per_1000'] = round(sum(tl.count(m) for m in MARKERS)/n*1000, 1)
    M['D5_marker_coverage_pct'] = per_ns(sum(1 for s in sents if any(m in s.lower() for m in MARKERS)))
    M['D6_conj_i_a_no_pct'] = per_n(sum(1 for w in lower if w in ('и','а','но','что','как','или')))
    M['D7_neighbor_overlap_jaccard'] = 0
    toks = [set(w.lower() for w in WORD.findall(s) if len(w) >= 4) for s in sents]
    ov = [len(toks[i]&toks[i+1])/max(1,len(toks[i]|toks[i+1])) for i in range(len(toks)-1)]
    M['D7_neighbor_overlap_jaccard'] = round(sum(ov)/max(1,len(ov)), 3)
    M['D8_first_sent_repeats_prev_pct'] = per_ns(sum(1 for i in range(1,len(toks)) if toks[i]&toks[i-1]))
    M['D9_we_nasha_work_per_1000'] = round((tl.count('настоящей работе')+tl.count('в работе')+tl.count('мы ')+tl.count('наша '))/n*1000, 1)
    M['D10_named_entity_chains'] = per_ns(sum(1 for s in sents if len(set(w for w in WORD.findall(s) if any(c.isupper() for c in w[1:]) or LATINISH.match(w))) >= 3))
    # --- E. Структура/риторика ---
    M['E1_paragraphs'] = np
    M['E2_sents_per_paragraph'] = round(ns/np, 1)
    M['E3_words_per_paragraph'] = round(n/np, 0)
    M['E4_map_of_text'] = 1 if re.search(r'в разделе|раздел \d', tl) else 0
    M['E5_lead_bold_or_label_pct'] = round(sum(1 for p in pars if re.match(r'^[А-ЯЁ][^.]{2,40}\.', p))/np*100, 0)
    M['E6_last_sent_final_marker_pct'] = round(sum(1 for p in pars if any(f in p.rstrip('.').lower().split('.')[-1] for f in FINAL))/np*100, 0)
    M['E7_first_sent_has_numbers_pct'] = round(sum(1 for p in pars if re.search(r'\d', p.split('.')[0]))/np*100, 0)
    M['E8_paragraph_with_numbers_pct'] = round(sum(1 for p in pars if re.search(r'\d', p))/np*100, 0)
    M['E9_first_sent_topic_len'] = round(sum(len(WORD.findall(p.split('.')[0])) for p in pars)/np, 1)
    M['E10_sections_count'] = len(re.findall(r'^.{0,60}$', t, flags=re.M)) and len([l for l in t.splitlines() if re.match(r'^(Аннотация|Введение|Заключение|\d\.)\s', l.strip())])
    # --- F. Человечность (научрук) ---
    M['F1_parenthetical_defs_per_1000'] = round(len(re.findall(r'[А-Яа-яЁёA-Za-z-]{2,40}\s*\([A-Za-zА-ЯЁ0-9 -]{1,30}\)', t))/n*1000, 1)
    M['F2_dash_definitions_per_1000'] = round(len(re.findall(r'\S+\s+—\s+это\s', t))/n*1000, 1)
    M['F3_examples_napример_per_1000'] = round(tl.count('например')/n*1000, 1)
    M['F4_negation_ne_pct'] = per_n(tl.count(' не ') + tl.count(' ни '))
    M['F5_meta_comments_per_1000'] = round(sum(tl.count(m) for m in ['в тексте не','не используются','не заявля','не показано','не выполнена','исключён','снят'])/n*1000, 1)
    M['F6_comparisons_protiv_per_1000'] = round(tl.count(' против ')/n*1000, 1)
    M['F7_estimates_slivaemye_pct'] = per_n(sum(1 for w in lower if w in ('более','менее','выше','ниже','лучше','хуже','важно','критичен','критична','сильный')))
    M['F8_introduced_terms_pct'] = per_n(sum(1 for w in words if ABBR.match(w)))
    M['F9_avg_words_before_abbr'] = round(n/max(1,len([w for w in words if ABBR.match(w)])), 0)
    M['F10_readability_proxy'] = round(M['B1_avg_sent_len'] + 8*M['A2_heavy_words_11plus_pct']/10, 1)
    out = {'label': label, 'words': n, 'sents': ns, 'paras': np}
    out.update(M)
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--gold', default='reports/las_theses_vas_2026-12-16/golubev_template.txt')
    ap.add_argument('--target', default='reports/las_theses_vas_2026-12-16/v11_full.md')
    ap.add_argument('--out', default='reports/las_theses_vas_2026-12-16/golubev_audit/metrics50.json')
    a = ap.parse_args()
    g = all_metrics(clean(a.gold, False), 'golubev')
    m = all_metrics(clean(a.target, True), 'target')
    out = Path(a.out); out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps({'gold': g, 'target': m}, ensure_ascii=False, indent=1))
    keys = [k for k in g if k.startswith(('A','B','C','D','E','F'))]
    diffs = []
    print(f"{'метрика':36s} {'Голубев':>8s} {'V11':>8s}")
    for k in keys:
        gv, mv = g[k], m[k]
        if isinstance(gv, (int, float)):
            print(f"{k:36s} {gv:8} {mv:8}")
            if gv == 0 and mv > 0: rel = 99
            elif gv == 0: rel = 0
            else: rel = abs(mv-gv)/abs(gv)
            if rel > 0.5: diffs.append((k, gv, mv, round(rel,2)))
    print('\n=== РАЗЛИЧИЯ (>50% относительный разрыв) ===')
    for k, gv, mv, r in sorted(diffs, key=lambda x: -x[3]):
        print(f"{k:36s} {gv:8} {mv:8} gap={r}")

if __name__ == '__main__':
    main()
