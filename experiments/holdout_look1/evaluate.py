#!/usr/bin/env python3
"""Score sealed article-role gold against complete PhysLib rankings.

Usage: python evaluate.py RUNS.json
RUNS.json: {"corpus_commit": "89365c8", "rankings": {card_id: [decl_name, ...]}}.
The script refuses to open rankings until gold.json and gold.sha256 exist.
"""

import gzip
import hashlib
import json
import sys
from pathlib import Path


HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "dataset/decls_physlib_89365c8.jsonl.gz"
DATA_SHA256 = "0ca5ad18cadcdefc7e56b091da623b12ab0878984d579bc7c4c0241678010efc"
BUDGETS = (20, 100, 1000, 12693)


def read_sealed(name):
    path = HERE / name
    seal = HERE / ("source_lock.sha256" if name == "source_cards.json" else "gold.sha256")
    entries = dict(line.split()[::-1] for line in seal.read_text().splitlines())
    digest = entries.get(name)
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"Seal mismatch: {name}")
    return json.loads(raw)


def corpus_names():
    if hashlib.sha256(DATA.read_bytes()).hexdigest() != DATA_SHA256:
        raise ValueError("Frozen corpus SHA-256 changed")
    with gzip.open(DATA, "rt", encoding="utf8") as stream:
        rows = (json.loads(line) for line in stream)
        names = [r["name"] for r in rows
                 if r["module"].startswith("Physlib.") and r["kind"] != "constructor"]
    if len(names) != 12693 or len(set(names)) != len(names):
        raise ValueError("Frozen corpus universe changed")
    return set(names)


def exact_support_sets(role):
    """Each inner set is jointly required; outer sets are interchangeable."""
    return [[name] for name in role["exact_alternatives"]] + role.get("exact_support_sets", [])


def validate_gold(source, gold, universe):
    cards = source["cards"]
    by_id = {c["id"]: c for c in gold["cards"]}
    if gold["corpus_commit"] != "89365c8" or set(by_id) != {c["id"] for c in cards}:
        raise ValueError("Gold corpus or card IDs disagree with source lock")
    if gold["source_cards_sha256"] != hashlib.sha256((HERE / "source_cards.json").read_bytes()).hexdigest():
        raise ValueError("Gold refers to a different source lock")
    for card in cards:
        roles = {r["role"]: r for r in by_id[card["id"]]["roles"]}
        if set(roles) != set(card["required_roles"]):
            raise ValueError(f"Role mismatch: {card['id']}")
        for role in roles.values():
            label, supports = role["label"], exact_support_sets(role)
            if label not in {"exact", "partial", "absent", "unknown"}:
                raise ValueError(f"Invalid label: {label}")
            if (label == "exact") != bool(supports):
                raise ValueError(f"Exact anchors inconsistent: {card['id']} / {role['role']}")
            if any(not isinstance(s, list) or not s or
                   any(not isinstance(n, str) for n in s) or
                   len(set(s)) != len(s) or not set(s) <= universe for s in supports):
                raise ValueError(f"Invalid exact anchors: {card['id']} / {role['role']}")
            if len({tuple(sorted(s)) for s in supports}) != len(supports):
                raise ValueError(f"Duplicate exact support sets: {card['id']} / {role['role']}")
    return by_id


def score(source, gold_by_id, rankings, universe):
    cards = source["cards"]
    if set(rankings) != {c["id"] for c in cards}:
        raise ValueError("Rankings must contain exactly the source cards")
    available_cards = []
    known_cards = []
    exact_roles = []
    for card in cards:
        roles = gold_by_id[card["id"]]["roles"]
        if all(r["label"] != "unknown" for r in roles):
            known_cards.append(card["id"])
        if all(r["label"] == "exact" for r in roles):
            available_cards.append(card["id"])
        exact_roles.extend((card["id"], r) for r in roles if r["label"] == "exact")
    positions = {}
    for card in cards:
        cid = card["id"]
        order = rankings[cid]
        if len(order) != len(universe) or set(order) != universe:
            raise ValueError(f"Ranking is not a full permutation: {cid}")
        positions[cid] = {name: i for i, name in enumerate(order, 1)}
    result = {
        "cards_total": len(cards),
        "cards_known": len(known_cards),
        "cards_unknown": len(cards) - len(known_cards),
        "corpus_available": {"count": len(available_cards), "denominator": len(known_cards)},
        "exact_roles": len(exact_roles),
        "budgets": {},
    }
    for budget in BUDGETS:
        hits = {}
        for cid, role in exact_roles:
            hits[cid, role["role"]] = any(
                all(positions[cid][n] <= budget for n in support)
                for support in exact_support_sets(role)
            )
        all_required = sum(all(hits[cid, r["role"]] for r in gold_by_id[cid]["roles"])
                           for cid in available_cards)
        result["budgets"][str(budget)] = {
            "all_required": {"count": all_required, "denominator": len(available_cards)},
            "role_recall": {"count": sum(hits.values()), "denominator": len(exact_roles)},
        }
    if result["budgets"][str(len(universe))]["all_required"]["count"] != len(available_cards):
        raise AssertionError("Full-corpus coverage failed")
    return result


def main(run_path):
    source = read_sealed("source_cards.json")
    gold = read_sealed("gold.json")
    universe = corpus_names()
    gold_by_id = validate_gold(source, gold, universe)
    runs = json.loads(run_path.read_text())
    if runs.get("corpus_commit") != gold["corpus_commit"]:
        raise ValueError("Run corpus commit mismatch")
    result = score(source, gold_by_id, runs["rankings"], universe)
    result["input_sha256"] = {
        "corpus": DATA_SHA256,
        "source": hashlib.sha256((HERE / "source_cards.json").read_bytes()).hexdigest(),
        "gold": hashlib.sha256((HERE / "gold.json").read_bytes()).hexdigest(),
        "evaluator": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "runs": hashlib.sha256(run_path.read_bytes()).hexdigest(),
    }
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python evaluate.py RUNS.json")
    main(Path(sys.argv[1]))
