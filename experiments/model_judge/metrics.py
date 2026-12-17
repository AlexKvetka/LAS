#!/usr/bin/env python3
"""Метрики судьи. Метка True = перевод верный. Ложное принятие: неверный -> yes; ложный отказ: верный -> no."""
from math import comb

def _tail(k, n, p):  # P(X >= k)
    return sum(comb(n, i) * p ** i * (1 - p) ** (n - i) for i in range(k, n + 1))

def cp(k, n, a=0.05):
    """интервал Клоппера–Пирсона бисекцией."""
    if n == 0: return (0.0, 1.0)
    def solve(f):
        lo, hi = 0.0, 1.0
        for _ in range(60):
            m = (lo + hi) / 2
            lo, hi = (m, hi) if f(m) else (lo, m)
        return lo
    low = 0.0 if k == 0 else solve(lambda p: _tail(k, n, p) < a / 2)
    high = 1.0 if k == n else solve(lambda p: 1 - _tail(k + 1, n, p) > a / 2)
    return (round(low, 3), round(high, 3))

def mcnemar(b, c):
    """точный двусторонний p по числам несовпадающих пар."""
    n = b + c
    return 1.0 if n == 0 else min(1.0, 2 * sum(comb(n, i) for i in range(min(b, c) + 1)) / 2 ** n)

def summary(verdicts, key):
    """verdicts: {id: yes|no|unsure|parse_error}; key: {id: bool}. parse_error считается unsure."""
    out = {}
    for label, name, bad in ((False, "incorrect", "yes"), (True, "correct", "no")):
        ids = [i for i in verdicts if key[i] is label]; n = len(ids)
        err = sum(verdicts[i] == bad for i in ids); un = sum(verdicts[i] not in ("yes", "no") for i in ids)
        out[name] = {"n": n, "error": err, "error_rate": round(err / n, 3) if n else None, "error_ci95": cp(err, n),
                     "abstain": un, "right": n - err - un}
    return out

def paired(v0, v1, key):
    ids = [i for i in v0 if i in v1 and key[i] is False]
    b = sum(v0[i] == "yes" and v1[i] != "yes" for i in ids); c = sum(v0[i] != "yes" and v1[i] == "yes" for i in ids)
    return {"n_incorrect": len(ids), "b0_only_false_accept": b, "m1_only_false_accept": c, "p": round(mcnemar(b, c), 4)}
