import json, pathlib
import pairs as P
def d(name="T.a", file="Physlib/A.lean", typ="∀ (a b : ℤ), a + b = b + a", doc="one two three four five six seven eight nine ten eleven twelve", **kw):
    return {"name": name, "file": file, "type": typ, "docstring": doc, "module": "Physlib.A", "is_theorem": True, **kw}
def test_filter():
    assert P.keep(d())
    assert not P.keep(d(doc="short")) and not P.keep(d(module="Mathlib.X")) and not P.keep(d(doc="auxiliary " * 13))
def test_iff_and_conjunct():
    k = {m["kind"]: m["mutant"] for m in P.extra_mutants("∀ (a : ℤ), a = 0 ↔ a + a = 0")}
    assert k["iff_to_imp"] == "∀ (a : ℤ), a = 0 → a + a = 0"
    k = {m["kind"]: m["mutant"] for m in P.extra_mutants("∀ (a : ℤ), a = a ∧ a ≤ a")}
    assert k["drop_conjunct"] == "∀ (a : ℤ), a = a"
def test_drop_hyp_only_if_unused():
    assert any(m["kind"] == "drop_binder_hyp" and "h" not in m["mutant"] for m in P.extra_mutants("∀ (a : ℤ) (h : 0 < a), 0 ≤ a"))
    assert not any(m["kind"] == "drop_binder_hyp" for m in P.extra_mutants("∀ (a : ℤ) (h : 0 < a), f a h = 0"))
def test_mutants_differ_and_unique():
    s = "∀ (a b : ℤ), a ≤ b → a < b + 1"; ms = P.mutants(s)
    assert ms and all(m["mutant"] != s for m in ms) and len({m["mutant"] for m in ms}) == len(ms)
def test_frozen_list():
    j = json.loads((pathlib.Path(P.__file__).parent / "out/pairs.json").read_text()); ps = j["pairs"]
    sp = lambda s: [p for p in ps if p["split"] == s]
    assert len(sp("test")) == 100 and len(sp("dev")) == 20
    assert not {p["file"] for p in sp("dev")} & {p["file"] for p in sp("test")}
    assert len({p["name"] for p in ps}) == len(ps) and all(p["mutant"] != p["original"] for p in ps)
