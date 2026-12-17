import metrics as M
def test_cp():
    assert M.cp(0, 60) == (0.0, 0.06) and M.cp(10, 24) == (0.221, 0.634) and M.cp(5, 5)[1] == 1.0
def test_mcnemar():
    assert M.mcnemar(0, 0) == 1.0 and abs(M.mcnemar(10, 0) - 2 / 1024) < 1e-12 and M.mcnemar(5, 5) == 1.0
def test_summary_and_paired():
    k = {"a": False, "b": False, "c": True, "d": True}
    s = M.summary({"a": "yes", "b": "unsure", "c": "no", "d": "yes"}, k)
    assert s["incorrect"]["error"] == 1 and s["incorrect"]["abstain"] == 1 and s["correct"]["error"] == 1 and s["correct"]["right"] == 1
    p = M.paired({"a": "yes", "b": "no"}, {"a": "no", "b": "no"}, k)
    assert p["b0_only_false_accept"] == 1 and p["m1_only_false_accept"] == 0
