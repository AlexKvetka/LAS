#!/usr/bin/env python3
"""Единый аудит научных тезисов: 110 метрик, связность и типографика PDF-образца."""
from __future__ import annotations
import argparse, json, re, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from thesis_metrics50 import clean, all_metrics
from thesis_metrics30 import feats as feats30
from thesis_discourse30 import feats as feats_d30
from thesis_coherence_audit import coherence_report

KEY_ROWS = [
    ("B1_avg_sent_len", "Средняя длина предложения, слов"),
    ("B4_sent_q90", "90-й перцентиль длины предложения"),
    ("B6_long_sents_25plus_pct", "Доля предложений ≥25 слов, %"),
    ("C1_semicolons", "Точки с запятой на 100 предложений"),
    ("C3_dashes_em", "Тире на 100 предложений"),
    ("C8_commas_per_sent", "Запятых на предложение"),
    ("E5_lead_bold_or_label_pct", "Абзацы с жирной меткой/двоеточием, %"),
]
KEY_D30 = [
    ("K2_compound_ssp_pct", "ССП-прокси (запятая + и/а/но), %"),
    ("K3_complex_spp_pct", "СПП (подчинительные связки), %"),
    ("K6_coord_conj_per_sent", "Сочинительных связок на предложение"),
    ("K7_subord_conj_per_sent", "Подчинительных связок на предложение"),
    ("L3_last_to_first_sent_bridge_pct", "Мостики конец→начало абзаца, %"),
    ("L10_top10_topic_concentration_pct", "Концентрация топ-10 терминов, %"),
    ("M1_goal_first_pos_pct", "Позиция первой цели, % текста"),
    ("M8_condition_scope_per_100", "Условия применимости на 100 предл."),
    ("M10_abstract_conclusion_overlap_pct", "Переклик аннотации и заключения, %"),
]
KEY_G30 = [
    ("G4_gerunds_per_1000", "Деепричастия на 1000 слов"),
    ("G5_participles_per_1000", "Причастия на 1000 слов"),
    ("G10_sent_len_variance", "Дисперсия длины предложений"),
    ("H1_hedges_per_1000", "Научная осторожность (хеджи) на 1000"),
    ("H2_boosters_per_1000", "Усилители категоричности на 1000"),
    ("H6_citations_per_1000", "Ссылки [n] на 1000 слов"),
    ("J4_prose_vs_list_lines_pct", "Доля строк-списков, %"),
    ("J10_dash_as_link_per_100", "Тире-связки на 100 предложений"),
]

def pdf_typography(pdf_path: str) -> dict:
    try:
        import fitz
    except ImportError:
        return {"error": "PyMuPDF (fitz) не установлен — типографика не измерена"}
    doc = fitz.open(pdf_path)
    pg = doc[0]
    fonts, intro_ys = {}, []
    in_intro = False
    xs0, xs1 = [], []
    for b in pg.get_text("dict")["blocks"]:
        for ln in b.get("lines", []):
            spans = ln.get("spans", [])
            if not spans:
                continue
            txt = "".join(s["text"] for s in spans).strip()
            for s in spans:
                if s["size"] >= 8.5:
                    fonts[f"{s['font']} {round(s['size'], 1)}pt"] = fonts.get(f"{s['font']} {round(s['size'], 1)}pt", 0) + 1
            if not txt or spans[0]["size"] < 9:
                continue
            if txt.lower() in ("введение", "introduction"):
                in_intro = True
                continue
            if in_intro:
                intro_ys.append(ln["bbox"][1])
                xs0.append(ln["bbox"][0])
            xs1.append(ln["bbox"][2])
    deltas = [round(intro_ys[i+1] - intro_ys[i], 1) for i in range(len(intro_ys)-1)]
    deltas = [d for d in deltas if 5 < d < 40]
    return {
        "pages": len(doc),
        "page_width_pt": round(pg.rect.width, 1),
        "fonts_top": sorted(fonts.items(), key=lambda kv: -kv[1])[:5],
        "min_x_pt": round(min(xs0), 1) if xs0 else None,
        "right_margin_pt": round(pg.rect.width - max(xs1), 1) if xs1 else None,
        "body_line_height_pt_median": sorted(deltas)[len(deltas)//2] if deltas else None,
        "first_line_indent_pt": round(xs0[0] - 35.6, 1) if xs0 else None,
    }

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--gold", required=True, help="Образец стиля (.txt или .md)")
    ap.add_argument("--target", required=True, help="Проверяемые тезисы (.md)")
    ap.add_argument("--out", required=True, help="Папка для audit_summary.json и AUDIT_REPORT.md")
    ap.add_argument("--ref-pdf", default=None, help="Необязательный PDF-образец для замера типографики")
    a = ap.parse_args()
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    g_md, t_md = a.gold.endswith(".md"), True
    gt, tt = clean(a.gold, g_md), clean(a.target, t_md)
    raw_gold = re.sub(r'^#+\s*', '', Path(a.gold).read_text(encoding="utf-8"), flags=re.M)
    raw_targ = re.sub(r'^#+\s*', '', Path(a.target).read_text(encoding="utf-8"), flags=re.M)
    res = {
        "m50": {"gold": all_metrics(gt, "gold"), "target": all_metrics(tt, "target")},
        "m30": {"gold": feats30(gt, "gold"), "target": feats30(tt, "target")},
        "d30": {"gold": feats_d30(gt, "gold"), "target": feats_d30(tt, "target")},
        "coherence": {"gold": coherence_report(raw_gold, "gold"), "target": coherence_report(raw_targ, "target")},
    }
    if a.ref_pdf:
        res["typography"] = pdf_typography(a.ref_pdf)
    (out / "audit_summary.json").write_text(json.dumps(res, ensure_ascii=False, indent=1), encoding="utf-8")

    lines = ["# Аудит тезисов против образца", "", f"- Образец: `{a.gold}` ({res['m50']['gold']['words']} слов прозы)", f"- Черновик: `{a.target}` ({res['m50']['target']['words']} слов прозы)", ""]
    def add_table(title, group, keys):
        lines.extend([f"## {title}", "", "| Метрика | Образец | Черновик |", "|---|---:|---:|"])
        for k, label in keys:
            gv, tv = res[group]["gold"].get(k), res[group]["target"].get(k)
            lines.append(f"| {label} (`{k}`) | {gv} | {tv} |")
        lines.append("")
    add_table("Ритм и пунктуация (50 базовых)", "m50", KEY_ROWS)
    add_table("Синтаксис, мостики и цели (+30 дискурс)", "d30", KEY_D30)
    add_table("Научный голос и структура (+30 голоса)", "m30", KEY_G30)
    cg, ct = res["coherence"]["gold"], res["coherence"]["target"]
    lines.extend(["## Связность и типографика", "",
                  f"- TF-IDF связность внутри абзацев (`cohesion_par`): образец {cg.get('cohesion_par')}, черновик {ct.get('cohesion_par')}",
                  f"- Семантическое перекрытие соседних предложений (`overlap_adj`): образец {cg.get('overlap_adj')}, черновик {ct.get('overlap_adj')}"])
    if "typography" in res:
        lines.extend(["", "### Замер PDF-образца", "", "```json", json.dumps(res["typography"], ensure_ascii=False, indent=2), "```"])
    lines.extend(["", "## Как читать разрывы", "",
                  "1. Сначала устраняй рубленые списки и лишние тире/точки с запятой (C1, C3, J4, J10) — это механическая читаемость.",
                  "2. Длину предложений (B1, B6) поднимай содержательным объединением связанных фраз с ясными запятыми (C8), а не водой. Следи, чтобы не выросла доля цепочек «, а …» (K6).",
                  "3. Мостики между абзацами (L3) и замыкание заключения на проблему аннотации (M10) улучшай только за счёт уже проверенных фактов. Не добавляй формулы, схемы или петли алгоритма, которых нет в коде/первичных отчётах.",
                  "4. Прокси-ограничения: K2 считает сочинительную связку даже при общем подлежащем (верхняя оценка ССП); различие предметных областей не требует нулевого разрыва в словаре (I5, L10) и числе ссылок (H6)."])
    (out / "AUDIT_REPORT.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(out / "AUDIT_REPORT.md")
    print(out / "audit_summary.json")

if __name__ == "__main__":
    main()
