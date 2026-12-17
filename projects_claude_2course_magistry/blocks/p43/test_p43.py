import json
import os
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import numpy as np

import embed


class P43Tests(unittest.TestCase):
    def test_topk_ties_and_self_exclusion(self):
        docs = [[name] for name in "abcde"]
        vectors = np.array([[2, 0], [1, 0], [1, 0], [1, 0], [0, 1]], dtype=np.float32)
        query = [{"name": "a"}, {"name": "outside"}]
        queries = np.array([[1, 0], [1, 0]], dtype=np.float32)
        result = embed.rank(vectors, queries, docs, query, 2)
        self.assertEqual(result, [["b", "c"], ["a", "b"]])

    def test_graph_uses_seed_edges_one_hop(self):
        edges = {"a": ["b", "self", "x"], "b": ["further"]}
        result = embed.closure({"name": "self"}, ["a", "c", "d", "b"], edges, 1)
        self.assertEqual(result, (3, {"a"}, {"a", "b", "x"}, {"a", "c", "d"}))

    def test_generated_kernels_with_stub_encoder(self):
        def encode(texts, label):
            if label == "queries":
                self.assertTrue(all(s.startswith(f"Instruct: {embed.INSTRUCTION}\nQuery: ") for s in texts))
            return np.eye(1, 4, dtype=np.float32).repeat(len(texts), axis=0)

        cases = [("kaggle_probe", 200, 10), ("kaggle_full", 53705, 2903)]
        for folder, n_docs, n_queries in cases:
            with self.subTest(folder=folder), TemporaryDirectory(dir=Path.cwd()) as tmp:
                script = runpy.run_path(f"{folder}/kernel_script.py")
                out = Path(tmp)
                revision = "a" * 40
                def load_encoder(lock, probe):
                    self.assertEqual(lock, revision)
                    self.assertEqual(probe, folder == "kaggle_probe")
                    return encode, revision

                original = script["assess"]

                def assess(*args):
                    self.assertTrue((out / "documents.npy").exists())
                    self.assertTrue((out / "queries.npy").exists())
                    return original(*args)

                env = dict(P43_REVISION=revision, P43_OUT=tmp, P43_INPUT="kaggle_full/dataset/p43-input.json.gz")
                with patch.dict(os.environ, env), patch.dict(script["main"].__globals__,
                                                              dict(load_encoder=load_encoder, assess=assess)):
                    script["main"](script["PAYLOAD"], script["metrics"], script["Counts"], script["CUTS"])
                self.assertEqual(np.load(out / "documents.npy").shape, (n_docs, 4))
                self.assertEqual(np.load(out / "queries.npy").shape, (n_queries, 4))
                results = json.loads((out / "results.json").read_text())
                self.assertEqual(len(results["retrieval"]), 4)
                self.assertEqual(len(results["lean"]), 6)
                self.assertEqual(len((out / "per_query.jsonl").read_text().splitlines()), n_queries)


if __name__ == "__main__":
    unittest.main()
