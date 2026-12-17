import csv
import gzip
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from accept import bootstrap, compare, edge_scores, match_graph


CLI = Path(__file__).with_name("accept.py").resolve()


def decl(name, kind="def", types=(), values=()):
    return dict(name=name, module="Physlib.Stub", kind=kind, type_deps=types, value_deps=values)


def node(name, node_id=None, module="Physlib.Stub"):
    return dict(id=name if node_id is None else node_id, name=name, module=module)


def edge(src, dst, role="usesInType", **fields):
    return dict(src=src, dst=dst, role=role, **fields)


class AcceptanceTest(unittest.TestCase):
    def test_matching_and_role_specific_scores(self):
        rows = {r["name"]: r for r in [decl("N.a", types=("b", "outside", "d"), values=("c",)),
                                       decl("b"), decl("c"), decl("d")]}
        graph = dict(nodes=[dict(node("a", 1), namespace="N"), node("b"), node("c"), node("x"),
                            node("d", module="Other"), node("b", 2), node("c", 2)],
                     edges=[edge(1, "b"), edge(1, "b"), edge(1, "c"), edge("b", 1),
                            edge(1, "c", "usesInValue", source="lean"), edge(1, 1), edge(2, "b")])
        matched, edges, mapping = match_graph(graph, rows)
        self.assertEqual(mapping["nodes"], dict(received=7, accepted=3, discarded={
            "name_outside_corpus": 1, "different_module": 1, "duplicate_id": 2}))
        self.assertEqual(mapping["edges"], dict(received=7, accepted=4, discarded={
            "duplicate_edge": 1, "self": 1, "unmatched_endpoint": 1}))
        scores = edge_scores(rows, matched, edges)
        self.assertEqual(scores["usesInType"]["precision"]["estimate"], 1 / 3)
        self.assertEqual(scores["usesInType"]["recall"]["estimate"], 1)
        self.assertEqual(scores["usesInType"]["gold_edges"]["discarded"]["target_unmatched"], 1)
        self.assertEqual(scores["usesInValue"]["precision"]["estimate"], 1)
        self.assertEqual(edge_scores(rows, matched, edges, True)["usesInValue"]["recall"]["estimate"], 0)

    def test_cli_retrieves_from_seeds_and_compares_previous(self):
        with TemporaryDirectory(dir=Path.cwd()) as tmp:
            tmp = Path(tmp)
            corpus, candidates, graph, previous = [tmp / name for name in
                                                   ("decls.jsonl.gz", "candidates.tsv", "graph.json", "previous.json")]
            ranking = [f"s{i}" for i in range(22)]
            rows = [decl("common", types=[f"c{i}" for i in range(300)] * 3),
                    decl("q", "theorem", types=("a", "b")), decl("a"), decl("b"),
                    decl("s0", types=("a", "b")), *map(decl, ranking[1:])]
            with gzip.open(corpus, "wt", encoding="utf-8") as stream:
                for row in rows:
                    stream.write(json.dumps(row) + "\n")
            with candidates.open("w", encoding="utf-8", newline="") as stream:
                writer = csv.writer(stream, delimiter="\t")
                writer.writerow(("cohort", "theorem", "candidate", "rank", "in_gold", "physkg_edge"))
                writer.writerows(("physics", "q", name, i, 1, 1) for i, name in enumerate(ranking, 1))
            command = [sys.executable, "-B", str(CLI), "--graph", str(graph), "--corpus", str(corpus),
                       "--candidates", str(candidates)]
            nodes = [node(name) for name in ("q", "a", "b", "s0")]
            graph.write_text(json.dumps(dict(nodes=nodes, edges=[edge("q", "b")])), encoding="utf-8")
            previous.write_text(subprocess.check_output(command, text=True), encoding="utf-8")
            graph.write_text(json.dumps(dict(nodes=nodes, edges=[edge("q", "b"),
                                                               edge("s0", "a", "usesInValue")])), encoding="utf-8")
            report = json.loads(subprocess.check_output([*command, "--previous", str(previous)], text=True))
            metrics = report["retrieval"]["recall_pct_and_delta_pp"]
            for key, expected in {"physkg": 50, "bm25_physkg_size": 0, "lean": 100,
                                  "physkg_minus_lean": -50}.items():
                self.assertEqual(metrics[key], {"estimate": expected, "ci95": [expected, expected]})
            self.assertEqual(report["previous"]["verdict"], "Стало лучше.")
            self.assertEqual(compare(report, report)["verdict"], "Улучшение не подтверждено.")
            self.assertEqual(compare(json.loads(previous.read_text()), report)["verdict"], "Стало хуже.")
            self.assertIn("различаются входные данные", compare(report, dict(report, inputs={}))[
                "verdict"])

    def test_bootstrap_resamples_modules_and_weights_queries(self):
        def average(sample):
            n, total = map(sum, zip(*sample))
            return [total / n]

        self.assertEqual(bootstrap({"small": (1, 0), "large": (20, 20)}, average),
                         [{"estimate": 20 / 21, "ci95": [0, 1]}])

    def test_empty_graph_has_undefined_scores(self):
        result = edge_scores({}, set(), {})["usesInType"]
        self.assertEqual(result["precision"], {"estimate": None, "ci95": None})
        self.assertEqual(result["recall"], {"estimate": None, "ci95": None})


if __name__ == "__main__":
    unittest.main()
