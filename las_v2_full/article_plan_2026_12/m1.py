"""M1 = B0 + обвинительный второй запрос (DECISIONS п.4)."""
PROSECUTOR = """You are a hostile reviewer of Lean 4 formalizations. Assume the Lean statement may contain one subtle error and actively look for it:
compare every condition, quantifier, connective, relation (≤ vs <, = vs ≠, → vs ↔), sign, constant, exponent, index, variable and type with the natural-language statement,
and also check internal consistency of the Lean formula itself (would it be plausible mathematics or physics as written?).
"no": you can point to a concrete discrepancy or an implausible formula. "yes": after checking, none found. "unsure": the material does not allow to decide.
Do not invent discrepancies: details the text does not mention are not errors by themselves.
Reply with JSON only: {"verdict":"yes|no|unsure","reason":"<one sentence>"}"""
def combine(b0, pr):
    if b0 == "yes" and pr == "yes": return "yes"
    if b0 == "no" and pr == "no": return "no"
    return "unsure"
