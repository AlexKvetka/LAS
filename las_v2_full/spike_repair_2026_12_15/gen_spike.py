#!/usr/bin/env python3
"""LAS-063 SPIKE: генератор 64 пар proof-repair (reference/corrupted) + T012_REFUTE.

4 семейства по 16 экземпляров. Разбиение train/eval по семействам зафиксировано
ДО порождения повреждений:
  - train: quad_pos (A), stat_point (B)
  - eval:  boundary_kkt (C), kkt_refute (D)

Каждая пара: {fam}{nn}_OK (эталонный proof, должен пройти) и {fam}{nn}_BAD
(детерминированное повреждение, обязано упасть с реальной ошибкой Lean).
Типы повреждений (цикл по nn % 4):
  0 drop_line   — удалена необходимая строка (unsolved goals)
  1 dup_line    — продублирована строка (unknown identifier / rw pattern)
  2 unknown_id  — имя simp-леммы изменено на несуществующее
  3 wrong_tactic— norm_num заменён на omega (не поддерживает ℝ)

ИДОМЫ (проверены LAS-062 run2, 2/2 ok, на этом же ядре Mathlib):
  - ТОЛЬКО скалярные матрицы `c • 1`; mulVec раскрывается парой
    `rw [Matrix.smul_mulVec, Matrix.one_mulVec]` (T042-style);
  - `Matrix.dotProduct` в текущей Mathlib ядра НЕ существует — не использовать;
  - облегчения через `simp [zero_smul, hinv, Matrix.smul_mulVec, Matrix.one_mulVec]`;
  - суммы по Fin 3 — `Fin.sum_univ_three`, вектора — литералы `![...]`.
Локального Lean нет; валидация — одним CPU-пакетом Kaggle (las_run.py).

T012_REFUTE — упрощённая, но семантически faithful форма T012 (critic_input):
отброшены eta00, квадратичный член (инстанцирование E=0 в доказательстве
законно: J4 с E=0 сводится к линейному функционалу) и IsMinOn (заменён
точным ∀-определением минимума на открытом шаре). Контрпример: E=0, η=(1,0,0):
inf на открытом шаре равен -1 и не достигается; свидетель k' = (c,0,0),
c = (k0 0 - 1)/2 улучшает любой предполагаемый минимизатор k0.
"""
import json
import random
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).parent
SEED = 20261215
MODEL = "spike_gen+k3"


def fr(x: Fraction) -> str:
    """Lean-числительное в стиле проверенных proof: -1/2, 2, 0."""
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"


def vec3(vals) -> str:
    return f"![{', '.join(fr(v) for v in vals)}]"


def smul_mat(c: Fraction) -> str:
    return f"(({fr(c)} : ℝ) • 1)"


M13 = "(1 : Matrix (Fin 3) (Fin 3) ℝ)"


def hmv_line(c: Fraction, k, ind: str = "") -> str:
    return (f"{ind}have hmv : (({fr(c)} : ℝ) • {M13}).mulVec {vec3(k)} = "
            f"({fr(c)} : ℝ) • {vec3(k)} := by\n"
            f"{ind}  rw [Matrix.smul_mulVec, Matrix.one_mulVec]")


# ---------------------------------------------------------------- family A (train)
def gen_quad_pos(rng):
    out = []
    for n in range(16):
        d = Fraction(rng.randint(2, 9))
        k = [Fraction(rng.randint(-2, 2)) for _ in range(3)]
        if all(v == 0 for v in k):
            k[0] = Fraction(1)
        st = (f"∀ (E : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ), "
              f"E = {smul_mat(d)} → k = {vec3(k)} → "
              f"0 < ∑ i : Fin 3, (E.mulVec k) i * k i")
        proof = (f"intro E k hE hk\n"
                 f"subst E\n"
                 f"subst k\n"
                 f"{hmv_line(d, k)}\n"
                 f"rw [hmv]\n"
                 f"norm_num [Fin.sum_univ_three]")
        out.append((f"A{n+1:02d}", st, proof))
    return out


# ---------------------------------------------------------------- family B (train)
def gen_stat_point(rng):
    out = []
    for n in range(16):
        p = Fraction(rng.randint(2, 9))
        eta = [Fraction(rng.randint(-3, 3)) for _ in range(3)]
        if all(v == 0 for v in eta):
            eta[1] = Fraction(2)
        k = [-eta[i] / p for i in range(3)]
        st = (f"∀ (E : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ) (et : Fin 3 → ℝ), "
              f"E = {smul_mat(p)} → k = {vec3(k)} → et = {vec3(eta)} → "
              f"∀ i : Fin 3, (E.mulVec k) i + et i = 0")
        proof = (f"intro E k et hE hk hη\n"
                 f"subst E\n"
                 f"subst k\n"
                 f"subst et\n"
                 f"{hmv_line(p, k)}\n"
                 f"rw [hmv]\n"
                 f"intro i\n"
                 f"fin_cases i <;> norm_num")
        out.append((f"B{n+1:02d}", st, proof))
    return out


# ---------------------------------------------------------------- family C (eval)
UNIT_VECS = [
    (Fraction(1), Fraction(0), Fraction(0)),
    (Fraction(3, 5), Fraction(4, 5), Fraction(0)),
    (Fraction(1, 3), Fraction(2, 3), Fraction(2, 3)),
    (Fraction(2, 3), Fraction(1, 3), Fraction(2, 3)),
    (Fraction(2, 7), Fraction(3, 7), Fraction(6, 7)),
    (Fraction(5, 13), Fraction(12, 13), Fraction(0)),
    (Fraction(6, 7), Fraction(2, 7), Fraction(3, 7)),
    (Fraction(1, 3), Fraction(2, 3), Fraction(2, 3)),
]


def gen_boundary_kkt():
    out = []
    for n in range(16):
        k = UNIT_VECS[n % len(UNIT_VECS)]
        assert sum(v * v for v in k) == 1, f"unit vector broken: {k}"
        lam = Fraction(2 + n % 4)
        eta = [-lam * k[i] for i in range(3)]
        st = (f"∀ (E : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ), "
              f"E = {smul_mat(lam)} → k = {vec3(k)} → "
              f"((∑ i : Fin 3, k i * k i) = 1 ∧ "
              f"∀ i : Fin 3, 2 * ({vec3(eta)} i + (E.mulVec k) i - (0 : ℝ) * k i) = 0)")
        proof = (f"intro E k hE hk\n"
                 f"subst E\n"
                 f"subst k\n"
                 f"constructor\n"
                 f"· norm_num [Fin.sum_univ_three]\n"
                 f"· intro i\n"
                 f"{hmv_line(lam, k, ind=chr(32) * 2)}\n"
                 f"  rw [hmv]\n"
                 f"  fin_cases i <;> norm_num")
        out.append((f"C{n+1:02d}", st, proof))
    return out


# ---------------------------------------------------------------- family D (eval)
# E = p•1, u = 0, eta = (a,b,0) с a²+b²=p: η·E⁻¹η = 1 (RHS истинна),
# ‖k‖² = 1/p ≠ 1 (LHS ложна) → ↔ ложна. Идома T042-verified.
D_PARAMS = [
    (2, 1, 1), (5, 1, 2), (8, 2, 2), (10, 1, 3),
    (13, 2, 3), (17, 1, 4), (18, 3, 3), (20, 2, 4),
    (2, 1, 1), (5, 1, 2), (8, 2, 2), (10, 1, 3),
    (13, 2, 3), (17, 1, 4), (18, 3, 3), (20, 2, 4),
]


def gen_kkt_refute():
    out = []
    body = ("(E - u • I3).det ≠ 0 → ∀ k : Fin 3 → ℝ, "
            "k = -((E - u • I3)⁻¹.mulVec η) → "
            "((∑ i : Fin 3, k i * k i) = 1 ↔ "
            "1 - (∑ i : Fin 3, η i * ((E - u • I3)⁻¹.mulVec η) i) = 0)")
    binders = "(η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ)"
    for n, (p, a, b) in enumerate(D_PARAMS):
        eta = (Fraction(a), Fraction(b), Fraction(0))
        k = (-Fraction(a, p), -Fraction(b, p), Fraction(0))
        st = f"∀ {binders}, {body}"
        proof = (
            "intro h\n"
            f"let A : Matrix (Fin 3) (Fin 3) ℝ := ({p} : ℝ) • 1\n"
            f"let B : Matrix (Fin 3) (Fin 3) ℝ := ((1/{p} : ℝ) • 1)\n"
            f"let eta : Fin 3 → ℝ := {vec3(eta)}\n"
            f"let k : Fin 3 → ℝ := {vec3(k)}\n"
            "have hAB : A * B = 1 := by\n"
            "  simp [A, B, smul_smul]\n"
            "have hinv : A⁻¹ = B := by\n"
            "  first\n"
            "  | exact Matrix.inv_eq_right_inv hAB\n"
            "  | exact Matrix.inv_eq_of_mul_eq_one_right hAB\n"
            "have hmv : (A - (0 : ℝ) • I3)⁻¹.mulVec eta = ((1/%d : ℝ)) • eta := by\n"
            "  simp [zero_smul, hinv, B, Matrix.smul_mulVec, Matrix.one_mulVec]\n"
            "have hdet : (A - (0 : ℝ) • I3).det ≠ 0 := by\n"
            "  simp [A, I3, Matrix.det_smul]\n"
            "have hk : k = -((A - (0 : ℝ) • I3)⁻¹.mulVec eta) := by\n"
            "  rw [hmv]\n"
            "  ext i\n"
            "  fin_cases i <;> norm_num [k, eta]\n"
            "have hiff := h eta A 0 hdet k hk\n"
            "rw [hmv] at hiff\n"
            "norm_num [k, eta, Fin.sum_univ_three] at hiff"
        ) % (p)
        out.append((f"D{n+1:02d}", st, proof, binders, body))
    return out


# ---------------------------------------------------------------- corruptions
def corrupt(tid, proof, kind):
    lines = proof.splitlines()
    if kind == 0:  # drop_line
        for idx in range(len(lines) - 1, -1, -1):
            s = lines[idx].strip()
            if s and not s.startswith("intro") and not s.startswith("constructor") \
                    and not s.startswith("have hiff :="):
                del lines[idx]
                return "\n".join(lines)
        raise ValueError(tid)
    if kind == 1:  # dup_line
        for idx, s in enumerate(lines):
            if s.strip().startswith(("subst", "rw [hmv] at hiff")):
                lines.insert(idx + 1, s)
                return "\n".join(lines)
        raise ValueError(tid)
    if kind == 2:  # unknown_id: существующее имя леммы -> несуществующее
        for cand in ("Fin.sum_univ_three", "Matrix.smul_mulVec",
                     "Matrix.one_mulVec", "Matrix.mul_apply"):
            if any(cand in l for l in lines):
                lines = [l.replace(cand, cand + "X") for l in lines]
                return "\n".join(lines)
        raise ValueError(tid)
    if kind == 3:  # wrong_tactic: norm_num -> omega
        lines = [l.replace("norm_num", "omega") if "norm_num" in l else l for l in lines]
        if all("omega" not in l for l in lines):
            raise ValueError(tid)
        return "\n".join(lines)
    raise ValueError(kind)


T012_BINDERS = "(η : Fin 3 → ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ)"
T012_BODY = ("E.IsSymm → ∃ k0 : Fin 3 → ℝ, "
             "(∑ i : Fin 3, k0 i * k0 i) < 1 ∧ "
             "∀ k : Fin 3 → ℝ, (∑ i : Fin 3, k i * k i) < 1 → "
             "(∑ i : Fin 3, η i * k0 i) ≤ (∑ i : Fin 3, η i * k i)")

# NOTE: rw [Fin.sum_univ_three] сам закрывает цель hsum (rfl), без «ring»;
# отрицательное произведение — mul_neg_of_pos_of_neg (mul_neg — про =, не про <).
T012_PROOF = """intro h
obtain ⟨k0, hnorm, hmin⟩ := h ![1, 0, 0] 0 Matrix.isSymm_zero
have hsum : ∑ i : Fin 3, k0 i * k0 i = k0 0 * k0 0 + k0 1 * k0 1 + k0 2 * k0 2 := by
  rw [Fin.sum_univ_three]
have hp : k0 0 * k0 0 ≤ ∑ i : Fin 3, k0 i * k0 i := by
  rw [hsum]
  linarith [mul_self_nonneg (k0 1), mul_self_nonneg (k0 2)]
have hp1 : k0 0 * k0 0 < 1 := lt_of_le_of_lt hp hnorm
have h1 : k0 0 < 1 := by nlinarith [hp1, sq_nonneg (k0 0 - 1)]
have hm1 : -1 < k0 0 := by nlinarith [hp1, sq_nonneg (k0 0 + 1)]
set c : ℝ := (k0 0 - 1) / 2 with hc
have hadm : (∑ i : Fin 3, (![c, 0, 0] : Fin 3 → ℝ) i * ![c, 0, 0] i) < 1 := by
  rw [Fin.sum_univ_three]
  norm_num
  have hexp : c * c - 1 = (c + 1) * (c - 1) := by ring
  have hmul : (c + 1) * (c - 1) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith
have hle := hmin ![c, 0, 0] hadm
have hL : (∑ i : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) i * k0 i) = k0 0 := by
  rw [Fin.sum_univ_three]
  norm_num
have hR : (∑ i : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) i * (![c, 0, 0] : Fin 3 → ℝ) i) = c := by
  rw [Fin.sum_univ_three]
  norm_num
rw [hL, hR] at hle
linarith"""


def main():
    rng = random.Random(SEED)
    fams = {
        "quad_pos": (gen_quad_pos(rng), "train"),
        "stat_point": (gen_stat_point(rng), "train"),
        "boundary_kkt": (gen_boundary_kkt(), "eval"),
        "kkt_refute": (gen_kkt_refute(), "eval"),
    }
    fam_meta = {}
    translations = []
    for fam, (items, split) in fams.items():
        fam_meta[fam] = {"split": split, "n": len(items), "ids": [x[0] for x in items]}
        for idx, item in enumerate(items):
            tid, st, proof = item[0], item[1], item[2]
            bad = corrupt(tid, proof, idx % 4)
            if fam == "kkt_refute":
                translations.append({"step_id": f"{tid}_OK", "mode": "neg", "model": MODEL,
                                     "statement": st, "binders": item[3], "body": item[4],
                                     "proof": proof})
                translations.append({"step_id": f"{tid}_BAD", "mode": "neg", "model": MODEL,
                                     "statement": st, "binders": item[3], "body": item[4],
                                     "proof": bad})
            else:
                translations.append({"step_id": f"{tid}_OK", "mode": "prove", "model": MODEL,
                                     "statement": st, "proof": proof})
                translations.append({"step_id": f"{tid}_BAD", "mode": "prove", "model": MODEL,
                                     "statement": st, "proof": bad})
    t012_statement = f"∀ {T012_BINDERS}, {T012_BODY}"
    translations.append({"step_id": "T012_REFUTE", "mode": "neg", "model": MODEL,
                         "statement": t012_statement,
                         "binders": T012_BINDERS, "body": T012_BODY, "proof": T012_PROOF})
    assert len(translations) == 129, len(translations)
    (HERE / "translations.json").write_text(json.dumps(translations, ensure_ascii=False, indent=1))
    meta = {"seed": SEED, "families": fam_meta,
            "corruptions": ["drop_line", "dup_line", "unknown_id", "wrong_tactic"],
            "t012": {"note": "simplified faithful form: eta00/quad term dropped (E=0 instantiation), IsMinOn -> explicit forall"},
            "idioms": "scalar matrices c•1 only; Matrix.smul_mulVec+Matrix.one_mulVec; no Matrix.dotProduct (unknown in kernel Mathlib)"}
    (HERE / "families.json").write_text(json.dumps(meta, ensure_ascii=False, indent=1))
    print(f"wrote {len(translations)} translations -> {HERE/'translations.json'}")


if __name__ == "__main__":
    main()
