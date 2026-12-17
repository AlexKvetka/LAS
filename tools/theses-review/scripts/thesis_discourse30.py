#!/usr/bin/env python3
"""30 метрик связности: синтаксис (ССП/СПП/БСП), межабзацный дискурс, цели/подцели."""
from __future__ import annotations
import argparse, json, math, re
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).parent))
from thesis_metrics50 import clean, sents_of, blocks, WORD
from thesis_metrics30 import GERUND, GERUND_FALSE, PARTICIPLE, PARTICIPLE_FALSE

SUBORD_WORDS = {'что', 'чтобы', 'если', 'когда', 'поскольку', 'хотя', 'будто', 'словно', 'ли'}
SUBORD_PHRASES = ['так как', 'потому что', 'несмотря на', 'прежде чем', 'после того как', 'в то время как', 'как только', 'перед тем как']
REL_PRONOUNS = {'который', 'которая', 'которое', 'которые', 'которого', 'которой', 'которых', 'которому', 'которым', 'которыми'}
COORD_CLAUSE = re.compile(r'(?:,|;)\s+(?:и|а|но|зато|однако|причём|притом|либо|или)\s+', re.I)
ANAPHORA = ['этот результат', 'этой работе', 'этой работы', 'этот метод', 'этого подхода', 'такой отчёт', 'такой подход',
            'данный метод', 'данной работе', 'указанные', 'указанный', 'полученный', 'полученные', 'предложенный',
            'предложенный протокол', 'рассмотренные', 'настоящая работа', 'настоящей работе']
CAUSE = ['поэтому', 'следовательно', 'таким образом', 'в результате', 'по этой причине', 'благодаря', 'из-за', 'потому что', 'так как', 'из-за этого']
CONTRAST = ['однако', 'в отличие', 'тем не менее', 'несмотря', 'тогда как', 'при этом', 'в то же время', 'хотя', 'в противоположность']
ADDITION = ['кроме того', 'также', 'в частности', 'например', 'более того', 'к тому же', 'причём', 'притом', 'далее', 'в свою очередь']
GOAL_PAT = re.compile(r'(цель|в настоящей работе|задача состоит|настоящая работа посвящена|работа посвящена)', re.I)
MEANS_END = ['для ', 'чтобы', 'с целью', 'для того чтобы', 'для оценки', 'для проверки', 'для поиска']
SUBGOALS = ['шаг', 'этап', 'компонент', 'первый', 'второй', 'третий', 'отдельно', 'независимо', 'задача']
GAPS = ['не гарантирует', 'не гарантируется', 'ограничен', 'ограничена', 'остаётся', 'остаются', 'не оценён', 'не оценена', 'пока', 'узкое место', 'недостаточно', 'неизвестно', 'не установлено', 'неустановленным']
FUTURE = ['запланирована', 'запланирован', 'предстоит', 'дальнейшая работа', 'намечена', 'будет открыт', 'станет возможной', 'планируется']
CONDITIONS = ['при ', 'если', 'в случае', 'условия', 'условии', 'ограничение', 'лимит', 'для задачи', 'на выборке', 'на корпусе', 'без ', 'при заданных']
FUNC = set('и в на с по для из у о от до при к за через между под над перед после без не что как а но или же это этот эта эти тот та те все всего его её их который которая которые мы наш при этом'.split())

def has_subord(sl: str) -> int:
    toks = set(WORD.findall(sl.lower()))
    hits = sum(1 for w in toks if w in SUBORD_WORDS) + sum(1 for w in toks if w in REL_PRONOUNS)
    hits += sum(sl.count(p) for p in SUBORD_PHRASES)
    return hits

def tfidf_cos(a: str, b: str) -> float:
    ca, cb = Counter(a), Counter(b)
    if not ca or not cb:
        return 0.0
    dot = sum(ca[k] * cb[k] for k in ca.keys() & cb.keys())
    na = math.sqrt(sum(v*v for v in ca.values()))
    nb = math.sqrt(sum(v*v for v in cb.values()))
    return round(dot / (na * nb), 3) if na and nb else 0.0

def content_lemmas(text: str, min_len=5) -> set[str]:
    return {w.lower() for w in WORD.findall(text) if len(w) >= min_len and w.lower() not in FUNC and not w[0].isdigit()}

def feats(t: str, label: str) -> dict:
    words = WORD.findall(t)
    lower = [w.lower() for w in words]
    n = len(words)
    sents = sents_of(t)
    ns = len(sents)
    pars = blocks(t)
    np_ = len(pars)
    tl = t.lower()
    per100 = lambda x: round(x / max(1, ns) * 100, 1)
    per1000 = lambda x: round(x / max(1, n) * 1000, 2)
    M = {}
    # --- K. Синтаксис: простые, ССП, СПП, БСП ---
    ssp, spp, bsp, mixed, simple = 0, 0, 0, 0, 0
    coord_tot, sub_tot, deep = 0, 0, 0
    for s in sents:
        sl = s.lower()
        c = len(COORD_CLAUSE.findall(sl))
        u = has_subord(sl)
        colon_bsp = bool(re.search(r'^[^:]{20,}:\s+[^.!?]+$', sl))
        dash_bsp = bool(re.search(r'^.{25,}\s+—\s+.{15,}$', sl))
        is_b = (colon_bsp or dash_bsp) and u == 0
        if c and u:
            mixed += 1
        if c:
            ssp += 1
        if u:
            spp += 1
        if is_b:
            bsp += 1
        if not c and not u and not is_b:
            simple += 1
        coord_tot += c
        sub_tot += u
        if u >= 2:
            deep += 1
    M['K1_simple_sent_pct'] = per100(simple)
    M['K2_compound_ssp_pct'] = per100(ssp)
    M['K3_complex_spp_pct'] = per100(spp)
    M['K4_nonconj_bsp_pct'] = per100(bsp)
    M['K5_mixed_ssp_spp_pct'] = per100(mixed)
    M['K6_coord_conj_per_sent'] = round(coord_tot / max(1, ns), 2)
    M['K7_subord_conj_per_sent'] = round(sub_tot / max(1, ns), 2)
    M['K8_spp_to_ssp_ratio'] = round(spp / max(1, ssp), 2)
    ger = sum(1 for w in lower if GERUND.search(w) and w not in GERUND_FALSE and len(w) >= 6)
    part = sum(1 for w in lower if PARTICIPLE.search(w) and w not in PARTICIPLE_FALSE and len(w) >= 6)
    M['K9_partic_gerund_per_100'] = per100(ger + part)
    M['K10_multi_subord_sent_pct'] = per100(deep)
    # --- L. Межабзацная связь и дискурс ---
    p_lems = [content_lemmas(p) for p in pars]
    sents_lems = [content_lemmas(s) for s in sents_of(pars[0])] if pars else []
    cos_vals = []
    bridges = 0
    first_links = 0
    par_sents = [sents_of(p) for p in pars]
    for i in range(len(pars)):
        if i > 0:
            cos_vals.append(tfidf_cos(' '.join(p_lems[i]), ' '.join(p_lems[i-1])))
            if len(p_lems[i] & p_lems[i-1]) >= 3:
                bridges += 1
            ps_prev = par_sents[i-1]
            if ps_prev and par_sents[i]:
                last_lem = content_lemmas(ps_prev[-1])
                first_lem = content_lemmas(par_sents[i][0])
                if last_lem & first_lem:
                    first_links += 1
    M['L1_adj_paragraph_cosine'] = round(sum(cos_vals) / max(1, len(cos_vals)), 3)
    M['L2_paragraphs_shared_topic_pct'] = per100(bridges) if np_ <= 1 else round(bridges / max(1, np_-1) * 100, 1)
    M['L3_last_to_first_sent_bridge_pct'] = round(first_links / max(1, np_-1) * 100, 1)
    M['L4_demonstrative_anaphora_per_100'] = per100(sum(tl.count(a) for a in ANAPHORA))
    M['L5_cause_result_per_100'] = per100(sum(tl.count(x) for x in CAUSE))
    M['L6_contrast_per_100'] = per100(sum(tl.count(x) for x in CONTRAST) + len(re.findall(r'(?<![а-яё])но(?![а-яё])', tl)))
    M['L7_addition_per_100'] = per100(sum(tl.count(x) for x in ADDITION))
    M['L8_introduced_citations_pct'] = per100(len(re.findall(r'\[\d', t)))
    M['L9_numbers_in_final_section'] = round(len(re.findall(r'\d+(?:[.,]\d+)?', pars[-1])) if pars else 0, 0)
    freq = Counter(w for w in lower if len(w) >= 5 and w not in FUNC and not w[0].isdigit())
    M['L10_top10_topic_concentration_pct'] = round(sum(c for _, c in freq.most_common(10)) / max(1, sum(freq.values())) * 100, 1)
    # --- M. Цели, подцели, вопросно-ответная связность ---
    goal_m = GOAL_PAT.search(t)
    M['M1_goal_first_pos_pct'] = round(goal_m.start() / max(1, len(t)) * 100, 1) if goal_m else 0.0
    M['M2_means_end_per_1000'] = per1000(sum(tl.count(x) for x in MEANS_END))
    M['M3_subgoal_markers_per_100'] = per100(sum(tl.count(x) for x in SUBGOALS) + len(re.findall(r'\(\d\)', t)))
    M['M4_gap_limitation_per_1000'] = per1000(sum(tl.count(x) for x in GAPS))
    M['M5_future_work_markers_per_1000'] = per1000(sum(tl.count(x) for x in FUTURE))
    M['M6_explicit_questions_pct'] = per100(t.count('?'))
    M['M7_rhetorical_or_implicit_q_pct'] = per100(sum(1 for s in sents if re.match(r'^(как|почему|зачем|что|когда|какой)\b', s.lower())))
    M['M8_condition_scope_per_100'] = per100(sum(tl.count(x) for x in CONDITIONS))
    meth_pars = pars[2:-1] if len(pars) > 4 else pars
    M['M9_paragraphs_with_purpose_pct'] = round(sum(1 for p in meth_pars if any(x in p.lower() for x in ('для ', 'чтобы', 'оценив', 'измер', 'сравн', 'показыв'))) / max(1, len(meth_pars)) * 100, 0)
    abs_lem = content_lemmas(pars[0]) if pars else set()
    fin_lem = content_lemmas(pars[-1]) if pars else set()
    M['M10_abstract_conclusion_overlap_pct'] = round(len(abs_lem & fin_lem) / max(1, len(abs_lem)) * 100, 1)
    return {'label': label, 'words': n, 'sents': ns, 'paras': np_, **M}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--gold', default='reports/las_theses_vas_2026-12-16/golubev_template.txt')
    ap.add_argument('--target', default='reports/las_theses_vas_2026-12-16/v16_full.md')
    ap.add_argument('--out', default='reports/las_theses_vas_2026-12-16/golubev_audit/discourse30_v16.json')
    a = ap.parse_args()
    g = feats(clean(a.gold, False), 'golubev')
    m = feats(clean(a.target, True), 'target')
    Path(a.out).write_text(json.dumps({'gold': g, 'target': m}, ensure_ascii=False, indent=1))
    print(f"{'метрика':40s} {'Голубев':>8s} {'V16':>8s}")
    for k, gv in g.items():
        if k.startswith(('K','L','M')):
            print(f"{k:40s} {gv!s:>8s} {m[k]!s:>8s}")

if __name__ == '__main__':
    main()
