"""Stub controls. No real pairs, corpus or graph are opened."""
import unittest
from unittest.mock import Mock, patch

from evaluate import (BatchBM25, Corpus, Counts, baseline, candidate_features,
                      file_is_test, filter_sample, frequencies, lean_graph, mask,
                      metrics, physkg, physkg_edge, premises, service)
from p11 import Task


def row(name, module="Physlib.Foo.Basic", kind="theorem", doc="", typ="Nat = Nat",
        type_deps=(), value_deps=(), file=""):
    return dict(name=name, module=module, kind=kind, docstring=doc, type=typ,
                type_deps=list(type_deps), value_deps=list(value_deps), file=file)


class StubTests(unittest.TestCase):
    def test_bm25_parity_and_self_exclusion(self):
        rows = [row("alpha", doc="energy flux"), row("beta", doc="energy source"),
                row("gamma", doc="energy flux flux"), row("theta", doc="unrelated"),
                row("zeta", doc="unrelated"), row("eta", doc="unrelated")]
        corpus = Corpus(rows, [Task("stub", "neverHere", "", "unused doc", "Float")])
        batched = BatchBM25(corpus)
        for query in ("energy flux flux", "energy", "misspelled", "energy Nat unrelated"):
            for n in (0, 1, 3, 30):
                self.assertEqual(batched.rank(query, "gamma", n),
                                 baseline(corpus, query, "gamma", n))
        self.assertEqual(mask("flux `Phys.F` and `x + y` energy"), "flux   and   energy")
        self.assertEqual(BatchBM25(Corpus([], [])).rank("energy", "gamma"), [])

    def test_premises_and_filter(self):
        data = [row("query", value_deps=("query", "Mathlib.aux", "source", "definition", "missing")),
                row("Mathlib.aux", module="Mathlib.Tactic.Core"), row("source"),
                row("definition", kind="def")]
        rows = {r["name"]: r for r in data}
        theorems = {r["name"] for r in data if r["kind"] == "theorem"}
        self.assertEqual(premises(data[0], theorems), {"Mathlib.aux", "source"})
        self.assertEqual(service("Foo.toLinearMap", "Physlib.Foo"), "to_prefix")
        self.assertEqual(service("Foo.instExample", "Physlib.Foo"), "instance_name")
        sample, audit, sampling = filter_sample(rows, data[:1], theorems)
        self.assertEqual(audit, {"received": 5, "accepted": 1, "discarded": {
            "self": 1, "not_a_corpus_theorem": 2, "tactic_module": 1}})
        self.assertEqual(sampling["accepted"], 2)
        self.assertEqual([(s["status"], s["premise"]) for s in sample],
                         [("removed", "Mathlib.aux"), ("kept", "source")])

    def test_gold_and_module_bootstrap(self):
        ranking = ["a"] + [f"x{i}" for i in range(10)] + ["b"]
        result = metrics([("m1", {"a", "b"}, ranking), ("m1", {"a"}, ranking),
                          ("m2", set(), ranking)], Counts(missing_theorem=1))
        self.assertEqual((result["received"], result["accepted"], result["modules"]), (4, 2, 1))
        self.assertEqual(result["recall@10"], [.75] * 3)
        self.assertEqual(result["all@10"], [.5] * 3)
        self.assertEqual(result["all@20"], [1.] * 3)

    def test_held_modules_and_graph(self):
        files = [f"Physlib/Foo/{i}.lean" for i in range(100)]
        train = next(f for f in files if not file_is_test(f))
        test = next(f for f in files if file_is_test(f))
        data = [row("query", file=train, type_deps=("gold",), value_deps=("gold",)),
                row("neighbor", file=train, type_deps=("gold", "query"), value_deps=("gold",)),
                row("held", module="Physlib.Foo.Held", file=test, value_deps=("gold",)),
                row("gold", module="Mathlib.Foo", kind="def")]
        rows = {r["name"]: r for r in data}
        freq, held, counts = frequencies(rows)
        self.assertEqual(held, {"Physlib.Foo.Held"})
        self.assertEqual(freq["gold"], 2)
        self.assertEqual(counts.result()["discarded"], {"test_module": 1})
        ids, graph, counts = lean_graph(rows, {"query"})
        self.assertEqual(graph[ids["query"]].nnz, 0)
        self.assertEqual(graph[ids["neighbor"], ids["gold"]], 1)
        self.assertEqual(counts["discarded"]["edge_incident_to_evaluation_theorem"], 2)

    def test_physkg_fully_qualified_and_module_matched(self):
        path = Mock()
        path.read_text.return_value = '''{
          "nodes": [
            {"id": 1, "name": "query", "namespace": "A", "module": "Physlib.Foo.Basic"},
            {"id": 2, "name": "gold", "namespace": "B", "module": "Physlib.Foo.Basic"},
            {"id": 3, "name": "wrong", "namespace": "A", "module": "Old"}
          ],
          "edges": [{"src": 1, "dst": 2}, {"src": 1, "dst": 3}]
        }'''
        rows = {name: row(name) for name in ("A.query", "B.gold", "A.wrong")}
        graph, counts = physkg(path, rows)
        self.assertEqual(counts["nodes"]["discarded"], {"different_module": 1})
        self.assertEqual(physkg_edge(graph, "A.query", "B.gold"), 1)
        self.assertEqual(physkg_edge(graph, "B.gold", "A.query"), 0)
        self.assertEqual(physkg_edge(graph, "A.query", "A.wrong"), "")

    @patch("evaluate.write_tsv")
    def test_candidate_features_exclude_own_frequency_and_edges(self, write):
        train = next(f"Physlib/Foo/{i}.lean" for i in range(100)
                     if not file_is_test(f"Physlib/Foo/{i}.lean"))
        query = row("query", file=train, type_deps=("gold",), value_deps=("gold",))
        anchor = row("anchor", file=train, kind="def", type_deps=("gold",), value_deps=("gold",))
        gold = row("gold", module="Mathlib.Foo", kind="def")
        rows = {r["name"]: r for r in (query, anchor, gold)}
        result = candidate_features(rows, {"dev": [(query, "query")]},
                                    {("dev", "query"): ["gold", "anchor"]},
                                    {"query": {"gold"}}, {"anchor", "gold"}, None)
        first, second = write.call_args.args[2]
        self.assertEqual((first["in_gold"], first["frequency"], first["lean_distance"]), (1, 1, 1))
        self.assertEqual((second["in_gold"], second["same_module"], second["lean_distance"]), (0, 1, 0))
        self.assertEqual(result["candidates"]["accepted"], 2)


if __name__ == "__main__":
    unittest.main()
