import run as R
def test_each_condition_contains_what_protocol_says():
    for _, i, p, t, _ in R.A:
        u = {c: R.build(c, i, p, t) for c in ("C1", "C2", "C3", "C4")}
        assert "Library definitions:" not in u["C1"] and "Earlier in the same paper" not in u["C2"]
        for c in ("C2", "C3", "C4"): assert "Library definitions:" in u[c], (i, c)
        for c in ("C3", "C4"): assert "Earlier in the same paper" in u[c], (i, c)
