"""Triviality flag: reference proof closes with a single simp/trivial and the
declaration binds no explicit hypotheses.

Scans the Physlib source tree (passed explicitly, e.g. the Kaggle checkout).
When no source tree is available the flag stays null and the stats report
counts it -- a skipped flag is a counted omission, not a silent default.

Heuristic, deliberately conservative:
  - declaration block = from `theorem <name>` to the next top-level
    declaration keyword at the same indentation;
  - trivial body: `:= by simp`, `:= by trivial`, optionally with bracket args
    or `using <term>`, and no further tactic line;
  - hypotheses: explicit binders `(<name> : <type>)` / `{<name> : <type>}`
    whose type is not obviously a type/term (no `Type`, `Sort`, `→` and not a
    capitalised namespace head followed only by such). Instance binders `[...]`
    and universe/`{ι : Type}` binders do not count.
"""

from __future__ import annotations

import re
from pathlib import Path

_DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:theorem|lemma)\s+([\w'.]+)")
_TRIVIAL = re.compile(r"^:=\s*by\s+(simp|trivial)(\s*\[[^\]]*\])?(\s+using\s+.+?)?\s*$")
_NEXT = re.compile(r"^(?:@[\w]+|noncomputable|private|protected|open|namespace|section|end\b|"
                   r"theorem|lemma|def|abbrev|instance|axiom|example|inductive|structure)\b")
_BINDER = re.compile(r"[({]\s*([\w']+)\s*:\s*([^,)}\]]+)")


def _block(lines: list[str], start: int) -> list[str]:
    block = [lines[start]]
    for line in lines[start + 1:]:
        if line.strip() and _NEXT.match(line):
            break
        block.append(line)
    return block


def _has_hypothesis(statement: str) -> bool:
    for _, type_ in _BINDER.findall(statement):
        type_ = type_.strip()
        if "Type" in type_ or "Sort" in type_ or "→" in type_:
            continue
        if re.match(r"^[A-Z][\w'.]*(\s|$)", type_):
            continue
        return True
    return False


def scan(source: Path) -> dict[str, bool]:
    """theorem name -> trivial flag, for every theorem/lemma in the tree."""
    flags: dict[str, bool] = {}
    for path in sorted(source.rglob("*.lean")):
        try:
            lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
        except OSError:
            continue
        for i, line in enumerate(lines):
            match = _DECL.match(line.strip())
            if not match:
                continue
            block = _block(lines, i)
            body = " ".join(part.strip() for part in block)
            _, _, tail = body.partition(":=")
            tail = (":=" + tail) if tail else ""
            trivial = bool(_TRIVIAL.match(tail.strip())) if tail else False
            statement = body.partition(":=")[0]
            flags[match.group(1)] = bool(trivial and not _has_hypothesis(statement))
    return flags
