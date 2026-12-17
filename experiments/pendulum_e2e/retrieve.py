"""Repeat the sealed pendulum development query using the existing LAS ranker."""
import argparse
import gzip
import hashlib
import json
import runpy
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("evaluator", type=Path, help="Path to the pendulum development eval.py")
args = parser.parse_args()
evaluator = runpy.run_path(str(args.evaluator.resolve()))
cards = evaluator["verified_json"]("claims.json")["claims"]
card = next(card for card in cards if card["id"] == "released_from_rest_energy")
corpus = evaluator["DATA"]
with gzip.open(corpus, "rt", encoding="utf-8") as source:
    rows = [
        row for row in map(json.loads, source)
        if row["module"].startswith("Physlib.") and row["kind"] != "constructor"
    ]
ranker = evaluator["RichBM25"](rows)
order = list(evaluator["scored"](ranker, card["query"], len(rows)))
top20 = [
    {"rank": rank, "name": rows[index]["name"], "module": rows[index]["module"]}
    for rank, index in enumerate(order[:20], 1)
]
print(json.dumps({
    "card": card,
    "corpus_count": len(rows),
    "corpus_sha256": hashlib.sha256(corpus.read_bytes()).hexdigest(),
    "top20": top20,
}, ensure_ascii=False, indent=2))
