from io import StringIO
from pathlib import Path
import unittest
from unittest.mock import patch

from p38 import CachedRanker, Pipeline, closure_edges, np, p27, read_requests
from stepfun.kernel_template import build_prompt


def entries(*names):
    return {name: {"name": name, "type": "Type", "docstring": "Описание"} for name in names}


class Tokenizer:
    def apply_chat_template(self, messages, **_):
        return messages[-1]["content"]


class PipelineTest(unittest.TestCase):
    def test_order_budget_and_prompt(self):
        links = {"seed": ["z", "a", "a", "goal", "missing"], "library": ["never"], "a": ["never"]}
        pipeline = Pipeline(entries("goal", "seed", "library", "z", "a", "never"),
                            {"d01": "goal"}, {"seed", "a"}, links.__getitem__, None)
        ranking = ["goal", "seed", "library", "seed"]
        result = pipeline.context("d01", ranking, None)
        context = result["context"]
        self.assertEqual([(r["name"], r["source"], r["rank"]) for r in context],
                         [("seed", "search", 1), ("library", "search", 2),
                          ("a", "graph", 3), ("z", "graph", 4)])
        counts = result["counts"]
        self.assertEqual(counts["search"]["discarded"], {"target_theorem": 1, "duplicate": 1})
        self.assertEqual(counts["graph"]["discarded"],
                         {"duplicate": 1, "target_theorem": 1, "outside_definition_index": 1})
        render = lambda items: build_prompt(Tokenizer(), {"docstring": "Test", "context": items})
        self.assertEqual(counts["characters"], len(render(context)) - len(render([])))
        limit = len(render(context[:2])) - len(render([]))
        bounded = pipeline.context("d01", ranking, limit)
        self.assertEqual(bounded["context"], context[:2])
        self.assertEqual(bounded["counts"]["context"], {
            "received": 4, "accepted": 2, "discarded": {"char_limit": 2},
        })
        self.assertEqual(pipeline.context("d01", ranking, 0)["counts"]["characters"], 0)

    def test_lean_closure_prunes_common_and_nondefinitions(self):
        common = [f"common{i}" for i in range(300)]
        rows = {
            "seed": {"module": "Physlib.M", "type_deps": [*common, "rare", "theorem"]},
            "library": {"module": "Mathlib.M", "type_deps": [*common, "rare"]},
        }
        definitions = {"seed", "library", "rare", *common}
        self.assertEqual(closure_edges(rows, definitions, ["seed", "library"]), {"seed": ["rare"]})

    def test_cached_vectors_require_matching_text(self):
        manifest = {"documents": ["a", "goal", "z"],
                    "queries": [["physics", "goal"], ["dev", "goal"], ["physics", "other"]]}
        rows = {"goal": {"docstring": "text `name`"}, "other": {"docstring": "another"}}
        docs = np.array([[1, 0], [1, 1], [0, 1]], dtype=np.float32)
        queries = np.array([[1, 0], [0, 1], [1, 0]], dtype=np.float32)
        with patch("p38.read_json", return_value=manifest), patch("p38.np.load", side_effect=[docs, queries]):
            ranker = CachedRanker(Path("."), entries("a", "goal", "z"), rows)
        pipeline = Pipeline(entries("a", "goal", "z"), {"d01": "goal"}, set(), {}.get, ranker)
        requests = [{"id": key, "text": text} for key, text in (
            ("d01", "text `changed`"), ("goal", "wrong"), ("missing", "text"),
            ("other", "another"), ("z", " "),
        )]
        self.assertEqual(pipeline.rankings(requests, 2), [
            (["z", "a"], None), ([], "query_text_mismatch"), ([], "missing_query_vector"),
            (["a", "goal"], None), ([], "empty_text"),
        ])

    def test_jsonl_errors_are_counted(self):
        counts = p27.Counts()
        source = StringIO('bad\n[]\n{"id": 1, "text": "valid"}\n')
        self.assertEqual(list(read_requests(source, counts)), [{"id": 1, "text": "valid"}])
        self.assertEqual(counts.result()["discarded"], {"invalid_json": 1, "invalid_record": 1})


if __name__ == "__main__":
    unittest.main()
