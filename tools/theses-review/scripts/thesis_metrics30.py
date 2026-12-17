#!/usr/bin/env python3
"""+30 метрик (ресёрч-based): синтаксис, научный голос, лексические цепочки, структура."""
from __future__ import annotations
import argparse, json, re
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).parent))
from thesis_metrics50 import clean, sents_of, blocks, WORD

VOW = re.compile(r'[аеёиоуыэюяaeiouy]', re.I)
SUBORD = ['что', 'который', 'чтобы', 'если', 'когда', 'так как', 'поскольку', 'хотя', 'несмотря на', 'как только', 'после того как', 'прежде чем']
GERUND = re.compile(r'(ая|яя|вши(сь)?|ши(сь)?|ючи|ачи|[аяеё]в)$')
GERUND_FALSE = {'против', 'любовь', 'кровь', 'морковь', 'впрочем', 'отчасти'}
PARTICIPLE = re.compile(r'(вший|вшая|вшее|ющий|ющая|ющее|ющие|емый|емая|емое|имый|нный|нная|нное|нные|тый|тая|тое|тые)$')
PARTICIPLE_FALSE = {'эталонный', 'бессмысленный', 'бессмысленная', 'бессмысленное', 'законный', 'законная', 'удобный', 'удобная', 'нужный', 'нужная', 'нужные', 'прежний', 'прежняя', 'отдельный', 'отдельная', 'отдельные'}
PRESENT_FALSE = {'ответ', 'пакет', 'предел', 'момент', 'объект', 'субъект', 'проект', 'элемент', 'сегмент', 'секрет', 'результат', 'контакт', 'кандидат', 'дубликат', 'кабинет', 'портрет', 'агрегат', 'стандарт', 'формат', 'график', 'список', 'период', 'метод', 'параметр', 'алгоритм', 'ритм', 'механизм', 'симптом', 'компилятор', 'редактор', 'генератор', 'интеграл', 'вектор', 'фактор', 'сектор', 'маятник', 'вердикт'}
INF = re.compile(r'(ть|ти|чь)$')
PREP = ['в','на','с','по','для','из','у','о','от','до','при','к','за','через','между','под','над','перед','после','без','ради']
HEDGES = ['в среднем','примерно','около','порядка','можно ожидать','как правило','по-видимому','вероятно','свидетельствует','указывает на','предположительно','оценочно','в целом','как минимум']
BOOSTERS = ['точно','строго','все записи','всегда','однозначно','доказано','гарантированно','никогда']
IMPERS = ['представляет собой','является','составляет','достигает','имеет место','получены','выполнен','проведён','используется','применяется','рассматривается','оценивается','сравнивается','составил','составила']
FUNC = set('и в на с по для из у о от до при к за через между под над перед после без не что как а но или же это этот эта эти тот та те все всего его её их который которая которые которые мы наш при этом в настоящей работе'.split())

def feats(t, label):
    words = WORD.findall(t)
    lower = [w.lower() for w in words]
    n = len(words)
    sents = sents_of(t)
    ns = len(sents)
    pars = blocks(t)
    per1000 = lambda x: round(x / n * 1000, 2)
    per100 = lambda x: round(x / ns * 100, 1)
    M = {}
    # --- G. Синтаксис и плотность ---
    M['G1_syllables_per_word'] = round(sum(len(VOW.findall(w)) for w in words) / n, 2)
    M['G2_chars_per_word'] = round(sum(len(w) for w in words) / n, 2)
    tl = t.lower()
    M['G3_subordinates_per_100'] = per100(sum(len(re.findall(r'(?<![а-яё])' + re.escape(s) + r'(?![а-яё])', tl)) for s in SUBORD))
    ger = sum(1 for w in lower if GERUND.search(w) and w not in GERUND_FALSE and len(w) >= 6)
    M['G4_gerunds_per_1000'] = per1000(ger)
    part = sum(1 for w in lower if PARTICIPLE.search(w) and w not in PARTICIPLE_FALSE and len(w) >= 6)
    M['G5_participles_per_1000'] = per1000(part)
    inf = sum(1 for w in lower if INF.search(w) and len(w) >= 5 and w not in ('стать','части'))
    M['G6_infinitives_per_1000'] = per1000(inf)
    M['G7_prepositions_per_100'] = round(sum(1 for w in lower if w in PREP) / n * 100, 1)
    M['G8_function_words_pct'] = round(sum(1 for w in lower if w in FUNC) / n * 100, 1)
    M['G9_est_clauses_per_sent'] = round(1 + sum(len(re.findall(r'(?<![а-яё])' + re.escape(s) + r'(?![а-яё])', tl)) for s in SUBORD)/ns, 2)
    lens = [len(WORD.findall(s)) for s in sents]
    M['G10_sent_len_variance'] = round(sum((x-sum(lens)/ns)**2 for x in lens)/ns, 1)
    # --- H. Научный голос ---
    M['H1_hedges_per_1000'] = per1000(sum(tl.count(h) for h in HEDGES))
    M['H2_boosters_per_1000'] = per1000(sum(tl.count(b) for b in BOOSTERS))
    M['H3_impersonal_per_1000'] = per1000(sum(tl.count(i) for i in IMPERS))
    # given-new: первое слово предложения встречалось в предыдущем
    given = 0
    toks = [[w.lower() for w in WORD.findall(s)] for s in sents]
    for i in range(1, len(toks)):
        if toks[i] and toks[i][0] in set(toks[i-1]):
            given += 1
    M['H4_given_new_pct'] = per100(given)
    M['H5_self_mention_per_1000'] = per1000(tl.count('мы ') + tl.count('наш') + tl.count('автор'))
    M['H6_citations_per_1000'] = per1000(len(re.findall(r'\[\d', t)))
    first_words = [tt[0] for tt in toks if tt]
    M['H7_opener_diversity'] = round(len(set(first_words)) / max(1, len(first_words)), 2)
    M['H8_pronoun_start_pct'] = per100(sum(1 for fw in first_words if fw in ('это','этот','эта','эти','он','она','они','такой','такие','его','её','их')))
    M['H9_present_tense_share_pct'] = round(sum(1 for w in lower if re.search(r'(ет|ут|ит|ат|ят)$', w) and w not in FUNC and w not in PRESENT_FALSE)/n*100, 1)
    M['H10_imperative_or_modal'] = per1000(sum(tl.count(m) for m in ['следует','нужно','требуется','необходимо','важно','достаточно']))
    # --- I. Лексические цепочки ---
    chains = []
    for p in pars:
        pt = [[w.lower() for w in WORD.findall(s) if len(w) >= 5 and w.lower() not in FUNC] for s in sents_of(p)]
        c = Counter()
        for tt in pt: c.update(set(tt))
        if c:
            top = c.most_common(1)[0]
            chains.append(top[1] / max(1, len(pt)))
    M['I1_topic_word_coverage'] = round(sum(chains)/max(1,len(chains)), 2)
    M['I2_avg_chain_top_freq'] = round(sum(c for c in chains)/max(1,len(chains)), 2)
    # повтор слова абзаца в начале следующего предложения
    cont = []
    for p in pars:
        pt = [[w.lower() for w in WORD.findall(s)] for s in sents_of(p)]
        if len(pt) < 2: continue
        k = sum(1 for i in range(1,len(pt)) if set(pt[i]) & set(pt[i-1]))
        cont.append(k/(len(pt)-1))
    M['I3_intra_paragraph_continuity'] = round(sum(cont)/max(1,len(cont)), 2)
    openers = Counter()
    for p in pars:
        pt = sents_of(p)
        if pt:
            fw = WORD.findall(pt[0])
            if fw: openers[fw[0].lower()] += 1
    M['I4_paragraph_opener_top3'] = ', '.join(f'{w}({c})' for w, c in openers.most_common(3))
    M['I5_distinct_content_lemmas'] = len({w for w in lower if len(w) >= 5 and w not in FUNC})
    # --- J. Структура ---
    M['J1_avg_paragraph_words_cv'] = round((sum((len(WORD.findall(p))-sum(len(WORD.findall(p)) for p in pars)/len(pars))**2 for p in pars)/len(pars))**0.5/(sum(len(WORD.findall(p)) for p in pars)/len(pars)), 2)
    M['J2_paragraphs_ending_with_number_pct'] = round(sum(1 for p in pars if re.search(r'\d[ .%)]*$', p))/len(pars)*100, 0)
    M['J3_number_position_in_paragraph'] = round(sum((m.start()/len(p)) for p in pars for m in [re.search(r'\d', p)] if m)/max(1,sum(1 for p in pars if re.search(r'\d', p))), 2)
    M['J4_prose_vs_list_lines_pct'] = round(sum(1 for ln in t.splitlines() if re.match(r'^\s*(\-|\d+\.|\(|\[)', ln))/max(1,len([l for l in t.splitlines() if l.strip()]))*100, 0)
    M['J5_sentences_with_citation_pct'] = per100(sum(1 for s in sents if re.search(r'\[\d', s)))
    M['J6_avg_words_first_sentence_par'] = round(sum(len(WORD.findall(sents_of(p)[0])) for p in pars if sents_of(p))/len(pars), 1)
    M['J7_sentences_starting_with_number_pct'] = per100(sum(1 for tt in toks if tt and tt[0][0].isdigit()))
    M['J8_mid_sentence_number_pct'] = round(sum(1 for tt in toks if any(w[0].isdigit() for w in tt[1:-1]))/ns*100, 0)
    M['J9_comma_before_subordinator_pct'] = per100(t.count(', что') + t.count(', если') + t.count(', когда'))
    M['J10_dash_as_link_per_100'] = per100(t.count(' — '))
    return {'label': label, 'words': n, 'sents': ns, 'paras': len(pars), **M}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--gold', default='reports/las_theses_vas_2026-12-16/golubev_template.txt')
    ap.add_argument('--target', default='reports/las_theses_vas_2026-12-16/v15_full.md')
    ap.add_argument('--out', default='reports/las_theses_vas_2026-12-16/golubev_audit/metrics30.json')
    a = ap.parse_args()
    g = feats(clean(a.gold, False), 'golubev')
    m = feats(clean(a.target, True), 'target')
    Path(a.out).write_text(json.dumps({'gold': g, 'target': m}, ensure_ascii=False, indent=1))
    keys = [k for k in g if k.startswith(('G','H','I','J'))]
    print(f"{'метрика':38s} {'Голубев':>8s} {'V15':>8s}")
    diffs = []
    for k in keys:
        gv, mv = g[k], m[k]
        if isinstance(gv, (int, float)) and not isinstance(gv, bool):
            print(f"{k:38s} {gv:8} {mv:8}")
            if gv == 0:
                rel = 99 if mv > 0 else 0
            else:
                rel = abs(mv-gv)/abs(gv)
            if rel > 0.5: diffs.append((k, gv, mv, round(rel,2)))
    print('\n=== РАЗЛИЧИЯ (>50%) ===')
    for k, gv, mv, r in sorted(diffs, key=lambda x: -x[3]):
        print(f"{k:38s} {gv:8} {mv:8} gap={r}")

if __name__ == '__main__':
    main()
