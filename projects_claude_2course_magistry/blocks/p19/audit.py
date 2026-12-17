"""Measure P11 reference-name coverage and apply reviewed P19 attributions."""
from collections import defaultdict
import gzip
import json
import re

from round1 import HERE, load

CORPUS = HERE.parent / "p11/corpus/out/decls.jsonl.gz"
TOKEN = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
NOTATION = {"d12": ("∂[", "WaveVectorSpace.deriv"),
            "d14": ("𝓜", "QuantumMechanics.SpaceDHilbertSpace.mulOperator")}

# One primary block per independently generated answer, reviewed against its
# term, diagnostics and the actual prompt. B/C inherit only after load verifies copies.
SEARCH = {
    "A-d11-r1-a3": ("SM.repCharges", "SMCharges.toSpecies"),
    "A-d20-r1-a1": ("TensorSpecies.IsContrDualMatching",),
}
UNCLEAR = {"A-d07-r1-a1", "A-d07-r1-a3", "A-d19-r1-a1", "A-d18-r1-a2"}


def read_corpus(names):
    found = {}
    with gzip.open(CORPUS, "rb") as stream:
        for line in stream:
            if b'"module":"Physlib' not in line:
                continue
            row = json.loads(line)
            if row["module"].startswith("Physlib") and (names is None or row["name"] in names):
                found[row["name"]] = row
    return found


def written_names(original, deps, task):
    tails = defaultdict(list)
    for name in deps:
        tails[name.rsplit(".", 1)[-1]].append(name)
    names = set()
    for token in TOKEN.findall(original):
        parts = token.split(".")
        for end in range(len(parts), 0, -1):
            prefix = ".".join(parts[:end])
            if prefix in deps:
                names.add(prefix)
                parts = parts[end:]
                break
        else:
            # Unqualified fields of a local receiver, e.g. x.dual or F.NoExotics.
            parts = parts[1:] if len(parts) > 1 else parts
        names.update(tails[part][0] for part in parts if len(tails[part]) == 1)
    if task in NOTATION:
        notation, name = NOTATION[task]
        if notation not in original or name not in deps:
            raise ValueError(f"Outdated notation mapping for {task}")
        names.add(name)
    return names


def classify(key, verdict, term):
    if verdict["equivalent"] is True:
        return "proved", "both_directions"
    if verdict["reference_ok"] is False:
        return "checker", "reference_elaboration"
    if verdict["accepted"]:
        cause = "one_direction" if verdict["forward"] or verdict["backward"] else "no_directions"
    else:
        error = verdict["errors"][0]
        if error == "Rejected: empty Lean term" and not term.strip():
            return "extraction", "empty_term"
        if error.startswith("<input>:"):
            cause = "syntax"
        elif error.startswith(("Unknown identifier", "Unknown constant", "Invalid field")):
            cause = "name_or_field"
        elif error.startswith(("typeclass instance problem", "failed to synthesize instance")):
            cause = "typeclass"
        elif error.startswith(("Type mismatch", "Application type mismatch", "Function expected", "type expected")):
            cause = "type_or_application"
        else:
            raise ValueError(f"Unclassified diagnostic for {key}: {error}")
    return ("search" if key in SEARCH else "unclear" if key in UNCLEAR else "translator"), cause


def analyze():
    _, rows, prompts, answers, verdicts = load()
    declarations = read_corpus(None)
    tasks = {}
    attempts = {}
    for key, row in rows.items():
        task = prompts[key]["task_id"]
        context = [hit["name"] for hit in prompts[key]["prompt"]["context"][:10]]
        if len(context) != 10 or len(set(context)) != 10:
            raise ValueError(f"Expected ten distinct context names for {key}")
        ref = declarations[row["name"]]
        if ref["type"] != row["original"]:
            raise ValueError(f"Corpus type differs from the round-one reference for {key}")
        deps = set(ref["type_deps"])
        physlib = deps.intersection(declarations)
        visible = physlib.intersection(written_names(row["original"], deps, task))
        hits = visible.intersection(context)
        coverage = {"name": row["name"], "context": context, "needed": sorted(visible), "hits": sorted(hits),
                    "physlib": len(physlib), "physlib_hits": sorted(physlib.intersection(context)),
                    "all": len(deps), "all_hits": sorted(deps.intersection(context))}
        if tasks.setdefault(task, coverage) != coverage:
            raise ValueError(f"Context or reference varies within {task}")
        source = answers[key].get("reused_from", key)
        block, cause = classify(source, verdicts[key], row["lean_type"])
        if block == "search" and not set(SEARCH[source]).issubset(visible.difference(context)):
            raise ValueError(f"No missing reference anchor for {key}")
        attempts[key] = {"task": task, "arm": prompts[key]["arm"], "block": block, "cause": cause,
                         "accepted": verdicts[key]["accepted"], "reused": source != key}
    return tasks, attempts


if __name__ == "__main__":
    tasks, attempts = analyze()
    print(json.dumps({"tasks": tasks, "attempts": attempts}, ensure_ascii=False, indent=2))
