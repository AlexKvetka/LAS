#!/usr/bin/env python3
"""Сборка v25_full.tex из v25_full.md (pandoc + академическая вёрстка) и компиляция lualatex."""
from __future__ import annotations
import re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE / "v25_full.md"
BODY_TEX = HERE / ".v25_body.tex"
OUT_TEX = HERE / "v25_full.tex"

PREAMBLE = r"""\documentclass[12pt,a4paper]{article}
\usepackage{fontspec}
\setmainfont{Liberation Serif}
\setmonofont{DejaVu Sans Mono}[Scale=0.85]
\usepackage{polyglossia}
\setmainlanguage{russian}
\setotherlanguage{english}
\usepackage[a4paper,left=1.25cm,right=1cm,top=1.7cm,bottom=1.4cm]{geometry}
\usepackage{setspace}
\usepackage{longtable,array}
\usepackage{fancyhdr}
\usepackage{titlesec}
\usepackage{enumitem}
\usepackage{amsmath,amssymb}
\usepackage{xcolor}

\pagestyle{fancy}
\fancyhf{}
\fancyfoot[C]{\ttfamily\fontsize{11}{13}\selectfont\thepage}
\renewcommand{\headrulewidth}{0pt}

\setlength{\parindent}{1.25cm}
\setlength{\parskip}{0pt}
\linespread{1.25}

\titleformat{\section}{\normalfont\bfseries\fontsize{12}{14}\selectfont\centering}{}{0pt}{}
\titleformat{\subsection}{\normalfont\bfseries\fontsize{12}{14}\selectfont\centering}{}{0pt}{}
\titlespacing*{\section}{0pt}{10pt}{6pt}
\titlespacing*{\subsection}{0pt}{8pt}{4pt}

\newenvironment{abstractblock}{\singlespacing\setlength{\parindent}{0pt}\setlength{\parskip}{3pt}}{}
\newenvironment{refblock}{\singlespacing\setlength{\parindent}{0pt}\setlength{\parskip}{1pt}}{}
\emergencystretch=2em
\begin{document}
"""

POSTAMBLE = r"\end{document}" + "\n"

RU_TITLE = r"""\noindent\textbf{УДК 004.85}

\noindent{\bfseries Пошаговая проверка доказательств из физических статей с помощью Lean: протокол и предварительные результаты}

\noindent\textbf{А.А. Струповец\textsuperscript{1}, О.М. Атаева\textsuperscript{2}}

\noindent{\fontsize{10.5}{12.5}\selectfont
\textsuperscript{1} Московский физико-технический институт (национальный исследовательский университет) (Долгопрудный, Россия)

\noindent\textsuperscript{2} Федеральный исследовательский центр «Информатика и управление» Российской академии наук (Москва, Россия)\par}
\vspace{2pt}
"""

EN_TITLE = r"""\noindent\textbf{UDC 004.85}

\noindent{\bfseries Step-by-step verification of proofs from physics papers with Lean: protocol and preliminary results}

\noindent\textbf{A.A. Strupovets\textsuperscript{1}, O.M. Ataeva\textsuperscript{2}}

\noindent{\fontsize{10.5}{12.5}\selectfont
\textsuperscript{1} Moscow Institute of Physics and Technology (National Research University) (Dolgoprudny, Russia)

\noindent\textsuperscript{2} Federal Research Center ``Computer Science and Control'' of the Russian Academy of Sciences (Moscow, Russia)\par}
\vspace{2pt}
"""


def clean_anchors(tex: str) -> str:
    tex = re.sub(r"\\hypertarget\{[^}]*\}\{%\s*(\\(?:sub)?section\{[^}]*\})\\label\{[^}]*\}\}", r"\1", tex)
    tex = tex.replace("\\tightlist\n", "")
    return tex


def convert_table(tex: str) -> str:
    m = re.search(r"\\begin\{longtable\}.*?\\endhead\n(.*?)\\end\{longtable\}", tex, re.S)
    if not m:
        return tex
    body = m.group(1)
    cells = re.findall(r"\\begin\{minipage\}\[t\]\{0\.30\\columnwidth\}\\raggedright\n(.*?)\\strut\n\\end\{minipage\}", body, re.S)
    assert len(cells) % 3 == 0, f"unexpected table cells: {len(cells)}"
    rows = []
    for i in range(0, len(cells), 3):
        row = " & ".join(c.strip() for c in cells[i:i+3]) + r" \tabularnewline \hline"
        rows.append(row)
    cap = r"\noindent{\fontsize{10.5}{13}\selectfont Таблица 1. Компоненты протокола LAS: измеряемая метрика, полученное значение и условия проверки\par}" + "\n"
    header = (
        r"\begin{longtable}{|p{0.24\linewidth}|p{0.38\linewidth}|p{0.30\linewidth}|}" + "\n"
        r"\hline" + "\n"
        r"\textbf{Компонент и задача} & \textbf{Метрика и значение} & \textbf{Выборка и способ проверки} \tabularnewline \hline" + "\n"
        r"\endfirsthead" + "\n"
        r"\hline" + "\n"
        r"\textbf{Компонент и задача} & \textbf{Метрика и значение} & \textbf{Выборка и способ проверки} \tabularnewline \hline" + "\n"
        r"\endhead" + "\n"
    )
    new_tab = cap + header + "\n".join(rows) + "\n" + r"\end{longtable}"
    return tex[:m.start()] + new_tab + tex[m.end():]


def main():
    subprocess.run(["pandoc", SRC.name, "-f", "markdown", "-t", "latex", "--wrap=none", "-o", BODY_TEX.name], cwd=HERE, check=True)
    tex = clean_anchors(BODY_TEX.read_text(encoding="utf-8"))
    BODY_TEX.unlink(missing_ok=True)

    first_h1 = tex.find("\\section{Пошаговая проверка")
    abs_sub = tex.find("\\subsection{Аннотация}")
    intro_sub = tex.find("\\subsection{Введение}")
    bib_sub = tex.find("\\subsection{Литература}")
    udc_en = tex.find("UDC 004.85", bib_sub)
    end_en = tex.rfind("\\end{document}")
    assert min(first_h1, abs_sub, intro_sub, bib_sub, udc_en) >= 0

    abs_body = tex[abs_sub + len("\\subsection{Аннотация}"):intro_sub].strip()
    ru_main = tex[intro_sub:bib_sub].strip()
    bib_block = tex[bib_sub + len("\\subsection{Литература}"):udc_en].strip()
    en_abstract = tex[tex.find("\\subsection{Abstract}", udc_en) + len("\\subsection{Abstract}"):]
    if "\\end{document}" in en_abstract:
        en_abstract = en_abstract.split("\\end{document}")[0]

    bib_block = bib_block.replace("\\begin{enumerate}", "\\begin{enumerate}[leftmargin=1.1cm,itemsep=0pt,topsep=2pt]").replace("\\begin{enumerate}[leftmargin=1.1cm,itemsep=0pt,topsep=2pt]\n\\def\\labelenumi{\\arabic{enumi}.}", "\\begin{enumerate}[label=\\arabic*.,leftmargin=1.1cm,itemsep=0pt,topsep=2pt]")
    bib_block = re.sub(r"\\def\\labelenumi\{[^}]*\}\n?", "", bib_block)

    ru_main = convert_table(ru_main)

    doc = (
        PREAMBLE
        + RU_TITLE
        + "\n\\subsection*{Аннотация}\n\\begin{abstractblock}\n"
        + abs_body
        + "\n\\end{abstractblock}\n"
        + ru_main.replace("\\subsection{Введение}", "\\section*{Введение}", 1)
                 .replace("\\subsection{1. Аналогичные исследования}", "\\section*{1. Аналогичные исследования}", 1)
                 .replace("\\subsection{2. Протокол и метрики}", "\\section*{2. Протокол и метрики}", 1)
                 .replace("\\subsection{3. Результаты}", "\\section*{3. Результаты}", 1)
                 .replace("\\subsection{Заключение}", "\\section*{Заключение}", 1)
        + "\n\\section*{Литература}\n\\begin{refblock}\n"
        + bib_block
        + "\n\\end{refblock}\n\\clearpage\n\\selectlanguage{english}\n\\onehalfspacing\n"
        + EN_TITLE
        + "\n\\subsection*{Abstract}\n\\begin{abstractblock}\n"
        + en_abstract.strip()
        + "\n\\end{abstractblock}\n"
        + POSTAMBLE
    )
    # подавляем нумерацию разделов article, оставляя авторскую нумерацию 1., 2., 3.
    doc = doc.replace("\\begin{document}", "\\setcounter{secnumdepth}{0}\n\\begin{document}", 1)
    OUT_TEX.write_text(doc, encoding="utf-8")
    print("wrote", OUT_TEX)
    for run in (1, 2):
        proc = subprocess.run(["lualatex", "-interaction=nonstopmode", "-halt-on-error", OUT_TEX.name], cwd=HERE, capture_output=True, text=True)
        if proc.returncode != 0:
            print(proc.stdout[-2500:])
            sys.exit(1)
    for ext in ("aux", "log", "out"):
        (HERE / f"v25_full.{ext}").unlink(missing_ok=True)
    info = subprocess.check_output(["pdfinfo", str(HERE / "v25_full.pdf")], text=True)
    print([ln for ln in info.splitlines() if ln.startswith("Pages:")][0])


if __name__ == "__main__":
    main()
