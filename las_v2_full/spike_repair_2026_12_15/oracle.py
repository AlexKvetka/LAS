#!/usr/bin/env python3
"""oracle.py — офлайн-верификатор proof-repair для SPIKE-набора.

Пока нет локального Lean, проверка draft-а делается по результатам Kaggle-прогона
(run*/out/results.json) и translations.json:

  verify(task_id, statement, draft) -> {"ok": bool, "error": str|None}

Семантика: draft «принят», если он совпадает с эталонным proof задачи
(которая в прогоне прошла ok=true), и отклонён с диагностикой реального
Lean-вывода, если совпал с повреждённым (_BAD) вариантом. Прочие draft-ы —
"unknown" (окончательный вердикт даст только Kaggle в следующем прогоне).

Использование:
  from oracle import SpikeOracle
  orc = SpikeOracle(Path(__file__).parent)          # ищет translations.json
  orc.load_results("run2/out/results.json")         # после fetch
  orc.verify("A01_BAD", "", "intro E k hE hk\n...")  # -> {"ok": ..., "error": ...}
"""
from __future__ import annotations

import json
from pathlib import Path


class SpikeOracle:
    def __init__(self, root: Path):
        self.root = Path(root)
        tr = json.loads((self.root / "translations.json").read_text())
        self.by_id = {t["step_id"]: t for t in tr}
        self.ok_proof = {}     # step_id -> reference proof (только прошедшие прогон)
        self.bad_proof = {}    # step_id -> corrupted proof + реальная ошибка
        self.errors = {}       # step_id -> errors_full из Kaggle

    def load_results(self, results_path):
        results_path = self.root / results_path
        results = {r["id"]: r for r in json.loads(results_path.read_text())}
        for tid, t in self.by_id.items():
            r = results.get(tid)
            if not r:
                continue
            if r.get("ok") and not t["step_id"].endswith("_BAD"):
                self.ok_proof[tid] = t["proof"]
            if not r.get("ok"):
                self.errors[tid] = "\n".join(r.get("errors") or [])
                self.bad_proof[tid] = t["proof"]
        return self

    def verify(self, task_id: str, statement: str, draft: str):
        """Вердикт по draft. Для _BAD-задач эталон — одноимённый _OK."""
        base = task_id[:-4] + "_OK" if task_id.endswith("_BAD") else task_id
        ref = self.ok_proof.get(base)
        if ref is not None and draft.strip() == ref.strip():
            return {"ok": True, "error": None}
        if task_id in self.bad_proof and draft.strip() == self.bad_proof[task_id].strip():
            return {"ok": False, "error": self.errors.get(task_id) or "corrupted proof (known-bad)"}
        if task_id in self.errors and draft.strip() == self.by_id[task_id]["proof"].strip():
            return {"ok": False, "error": self.errors[task_id]}
        return {"ok": False, "error": "unknown draft: verdict requires a Lean run"}

    def repair_targets(self, split=None):
        """Список задач для ремонта: все _BAD с известной реальной ошибкой."""
        fams = json.loads((self.root / "families.json").read_text())["families"]
        split_of = {tid: s for fam, m in fams.items() for tid in m["ids"] for s in [m["split"]]}
        out = []
        for tid in sorted(self.bad_proof):
            if tid.endswith("_BAD") and tid in self.errors:
                if split and split_of.get(tid[:3]) != split:
                    continue
                out.append({"task_id": tid,
                            "statement": self.by_id[tid]["statement"],
                            "draft": self.by_id[tid]["proof"],
                            "error": self.errors[tid]})
        return out
