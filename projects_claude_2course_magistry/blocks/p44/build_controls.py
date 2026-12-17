import gzip
import hashlib
import json
import re
import shlex
import subprocess
import sys
from collections import Counter

from jsonl import HERE, counts, write_atomic
from judge import CORPUS, canonical, description_reason


def rename(typ):
    # Pick an outer binder and replace whole identifiers, never projection names.
    binder = re.match(r"∀\s+[({]([a-zA-Z][\w']*)(?=[\s:])", typ)
    if not binder:
        raise ValueError("no_outer_binder")
    old = binder[1]
    fresh = next(name for name in ("x", "y", "z", "u", "v", "w")
                 if not re.search(rf"\b{name}\b", typ))
    return re.sub(rf"(?<![\w.']){re.escape(old)}(?![\w'])", fresh, typ)


def mutate(typ, kind, old, new):
    if kind == "same":
        return typ, rename(typ)
    if kind != "negate" and typ.count(old) != 1:
        raise ValueError("nonunique_edit")
    if kind == "drop_premise":
        assert old.endswith(" → ") and not new
        named = typ.replace(old, f"(h : {old[:-3]}) → ")
        return named, named.replace(f"(h : {old[:-3]}) → ", "", 1)
    if kind == "negate":
        if not (typ.endswith(old) and old.startswith(" ") and not new):
            raise ValueError("invalid_conclusion_edit")
        return typ, typ[:-len(old)] + f" ¬({old.strip()})"
    return typ, typ.replace(old, new, 1)


def build(command):
    spec = [line.split("|") for line in (HERE / "controls_spec.tsv").read_text().splitlines()
            if line and not line.startswith("#")]
    with (HERE / "../p35/controls_judge.jsonl").open() as source:
        old_names = {canonical(json.loads(line)["name"]) for line in source}
    wanted = {entry[0] for entry in spec}
    with gzip.open(CORPUS, "rt", encoding="utf-8") as source:
        declarations = {row["name"]: row for line in source
                        if (row := json.loads(line))["name"] in wanted}
    dropped, rows, proofs = Counter(), [], []
    prefix = ("import Mathlib\nuniverse u_1 u_2 u_3\nset_option autoImplicit false\n"
              "set_option linter.unusedVariables false\n"
              "set_option linter.unusedTactic false\n"
              "set_option linter.unreachableTactic false\n")
    for name, kind, old, new, witness in spec:
        base = declarations.get(name)
        doc = (base or {}).get("docstring") or ""
        reason = description_reason(doc)
        if canonical(name) in old_names:
            dropped["p35_theorem"] += 1
        elif not base or not base["is_theorem"]:
            dropped["missing_corpus_theorem"] += 1
        elif reason:
            dropped[reason] += 1
        else:
            try:
                original = " ".join(base["type"].split())
                source, candidate = mutate(original, kind, old, new)
            except ValueError as error:
                dropped[str(error)] += 1
                continue
            label = "same" if kind == "same" else "corrupt"
            if label == "corrupt":
                candidate = rename(candidate)
            key = hashlib.sha256(name.encode()).hexdigest()[:16]
            rows.append(dict(id=key, name=name, kind=kind, label=label, lean_type=candidate,
                             docstring=doc, file=base["file"], namespace=name.rpartition(".")[0]))
            proof = f"\n-- {name} [{key}]\nexample : {source} := @_root_.{name}\n"
            if source != original:
                proof += f"example : ({original}) = ({source}) := rfl\n"
            if label == "same":
                proof += f"example : ({source}) = ({candidate}) := rfl\n"
            else:
                tactic = witness[1:].replace("; ", "\n  ") if witness.startswith("!") else (
                    f"have bad := @h {witness}\n"
                    "  exact (of_decide_eq_false (by first | decide | native_decide)) bad"
                )
                proof += f"example : ¬({candidate}) := by\n  intro h\n  {tactic}\n"
            proofs.append(proof)

    check = HERE / "VerifyControls.lean"
    check.write_text(prefix + "".join(proofs), encoding="utf-8")
    run = subprocess.run([*command, str(check)], cwd=HERE, capture_output=True, text=True)
    if run.returncode:
        print(run.stdout + run.stderr, file=sys.stderr)
        print(json.dumps(counts(0, dropped + Counter(lean_batch_failed=len(rows)))),
              file=sys.stderr)
        return 1
    kinds = Counter(row["kind"] for row in rows)
    if len(kinds.keys() - {"same"}) < 4 or len(rows) - kinds["same"] < 40 or kinds["same"] < 30:
        print(json.dumps(counts(0, dropped + Counter(insufficient_coverage=len(rows)))),
              file=sys.stderr)
        return 1
    # Opaque IDs and deterministic mixed order avoid exposing edit types in the prompt order.
    write_atomic(HERE / "controls_judge.jsonl", sorted(rows, key=lambda row: row["id"]))
    print(json.dumps({**counts(len(rows), dropped), "kinds": kinds}, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    if len(sys.argv) != 2 or not shlex.split(sys.argv[1]):
        sys.exit("Usage: python3 -B build_controls.py 'bash lean-local'")
    sys.exit(build(shlex.split(sys.argv[1])))
