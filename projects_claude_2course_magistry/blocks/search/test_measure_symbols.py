from measure_symbols import additions, bootstrap, cohort, p27, score


def test_target_argument_never_enters_addition():
    path = next(f"Physlib/Stub{i}.lean" for i in range(100)
                if not p27.file_is_test(f"Physlib/Stub{i}.lean"))
    name = "target"
    row = dict(name=name, module="Physlib.Stub", kind="theorem", file=path,
               docstring="Use x and y, with zeta.", type_deps=["Physics.Gold"])
    source_text = """
variable (x : Physics.Gold) [Decidable True]
lemma helper (y : Neighbor) (z : Unmentioned) : True := by trivial
theorem target (secret : UniqueTargetType) : True := by trivial
variable (after : LaterType)
"""
    tasks, counts = cohort({name: row}, {"Physics.Gold"}, lambda _: source_text)
    extra = tasks[0][4]
    assert counts["source_alignment"]["accepted"] == 1
    assert extra["B"] == "x Physics.Gold Decidable True"
    assert "y Neighbor" in extra["C"]
    assert "Unmentioned" not in extra["C"]
    assert extra["D"] == "x Decidable True"
    assert all(not any(token in text for token in ("secret", "UniqueTargetType", "LaterType"))
               for text in extra.values())


def test_redaction_preserves_longer_identifiers_and_removes_short_name():
    found = {"variables": [("x", "Gold × P.Gold × Goldfish × Gold'")], "earlier": []}
    extra = additions(found, "", {"P.Gold"})
    assert extra["D"] == "x × × Goldfish × Gold'"


def test_test_path_is_never_read():
    path = next(f"Physlib/Holdout{i}.lean" for i in range(100)
                if p27.file_is_test(f"Physlib/Holdout{i}.lean"))
    row = dict(name="holdout", module="Physlib.Holdout", kind="theorem", file=path)

    def unexpected(_):
        raise AssertionError("opened a test path")

    tasks, counts = cohort({"holdout": row}, {"Gold"}, unexpected)
    assert tasks == []
    assert counts["eligibility"] == {"received": 1, "accepted": 0, "discarded": {"test_file": 1}}


def test_scoring_uses_top20_and_both_graph_budgets():
    class PipelineStub:
        def search(self, requests, top_k):
            assert requests == [("target", "query")]
            assert top_k == 20
            return [(["direct"], None)]

        def context(self, name, ranking, max_chars, reason):
            assert (name, ranking, reason) == ("target", ["direct"], None)
            assert max_chars in (None, 12000)
            names = ranking + (["graph"] if max_chars is None else [])
            return {"context": [{"name": n} for n in names], "counts": {}}

    result = score(PipelineStub(), "target", "query", {"direct", "graph"})
    assert result["top20"] == 0.5
    assert result["graph"][:2] == (1, 2)
    assert result["graph_12000"][:2] == (0.5, 1)


def test_bootstrap_resamples_whole_modules_with_task_weighted_recall():
    result = bootstrap([("a", 1), ("a", -1), ("b", 1)])
    assert result == {"tasks": 3, "modules": 2, "delta": 1 / 3, "ci95": [0, 1]}
    assert bootstrap([])["ci95"] is None
