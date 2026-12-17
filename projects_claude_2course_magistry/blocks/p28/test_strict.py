"""Stub transport tests; pass --lean PATH to also run the real Lean fixture."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from runtime import (AUDIT, DONE, EXPORTED, INAPPLICABLE, MUTATIONS, TEXT_REJECTED,
                     build_source, counts, parse_output, run)

HERE = Path(__file__).resolve().parent
PRELUDE = (HERE / "prelude.lean").read_text(encoding="utf-8")


def mutant(kind, name="p28Bounds"):
    return {"id": f"{name}-{kind}", "name": name, "label": "corrupt", "kind": kind,
            "lean_type": f"p28_mutate% {name} {kind}"}


ROWS = [
    {"id": "permute", "name": "p28FixtureRef", "label": "same",
     "lean_type": "p28_same% p28FixtureRef"},
    mutant("negate_conclusion", "p28FixtureRef"),
    {"id": "other-true", "name": "p28FixtureRef", "label": "other_true",
     "lean_type": "p28_decl% p28OtherTrue"},
    {"id": "symmetry", "name": "p28Eq", "label": "other_true", "lean_type": "p28_decl% p28EqFlip"},
    {"id": "iff-symmetry", "name": "p28Iff", "label": "other_true", "lean_type": "p28_decl% p28IffFlip"},
    {"id": "dependent-reorder", "name": "p28Dependent", "label": "same",
     "lean_type": "p28_same% p28Dependent"},
    *[mutant(kind, "p28Iff" if kind == "iff_to_imp" else "p28Bounds") for kind in MUTATIONS],
    mutant("strictness", "p28FixtureRef"),
    {"id": "unprintable", "name": "p28RoundTripRef", "label": "same",
     "lean_type": "p28_same% p28RoundTripRef"},
]
# Symmetry fixtures are explicit propositions, rather than corpus negatives.
FIXTURE = """
theorem p28FixtureRef (A B : Prop) (a : A) (_ : B) : A := a
theorem p28OtherTrue (A B : Prop) (a : A) (b : B) : A ∧ B := ⟨a, b⟩
theorem p28Eq (n m : Nat) (h : n = m) : n + 1 = m + 1 := congrArg (· + 1) h
theorem p28EqFlip (n m : Nat) (h : n = m) : m + 1 = n + 1 := (p28Eq n m h).symm
theorem p28Iff (A B : Prop) (_ : B) : (A ∧ B) ↔ A := ⟨And.left, fun a => ⟨a, ‹B›⟩⟩
theorem p28IffFlip (A B : Prop) (b : B) : A ↔ (A ∧ B) := (p28Iff A B b).symm
theorem p28Dependent (P : Nat → Prop) (n : Nat) (p : P n) (q : n = n) : P n :=
  (fun (_ : n = n) => p) q
theorem p28Bounds (n : Nat) (h : n ≤ 2) : n < 3 := Nat.lt_succ_of_le h
example : ¬ (∀ n : Nat, n < 3) := fun h => (by decide : ¬ (3 < 3)) (h 3)
def p28RoundTripProp (n : Nat) : Prop := n = n
theorem p28RoundTripRef (n : Nat) : p28RoundTripProp n := rfl
open PrettyPrinter Delaborator in
@[delab app.p28RoundTripProp] def p28BadPrint : Delab := pure ⟨mkIdent `p28MissingRoundTripSymbol⟩
"""


def message(line, severity, data):
    return json.dumps({"pos": {"line": line}, "severity": severity, "data": data})


def fixture():
    source, locations, proofs, rejected, end = build_source(ROWS, PRELUDE + FIXTURE, HERE, ("Lean",))
    source = source.splitlines()
    line = next(n for n, key in locations.items() if key == (0, "backward"))
    source[line - 1] = source[line - 1].replace("p28_link%", "(fun _ => p28FixtureRef)")
    return "\n".join(source) + "\n", locations, proofs, rejected, end


class StubTests(unittest.TestCase):
    def test_reference_theorem_audit(self):
        _, locations, proofs, rejected, end = fixture()
        diagnostics = [message(end, "information", DONE)]
        for pos, key in locations.items():
            if key not in proofs:
                continue
            cheat = key == (0, "backward")
            audit = {"proof": proofs[key], "constants": ["p28FixtureRef"] if cheat else [],
                     "blocked": ["p28FixtureRef"] if cheat else [], "spine": not cheat}
            diagnostics.append(message(pos, "information", AUDIT + json.dumps(audit)))
        rows = parse_output(ROWS, "\n".join(diagnostics), 0, locations, proofs, rejected, end)
        self.assertEqual(rows[0]["verdict"], "не установлено")
        self.assertEqual(rows[0]["reason"], "audit_blocked_constants")
        self.assertIsNone(rows[0]["directions"]["forward"]["reason"])
        self.assertEqual(rows[1]["verdict"], "эквивалентно")
        self.assertFalse(rows[1]["control_ok"])

    def test_missing_audit_fails_closed(self):
        _, locations, proofs, rejected, end = fixture()
        rows = parse_output(ROWS, message(end, "information", DONE), 0, locations, proofs, rejected, end)
        self.assertEqual(counts([r["reason"] for r in rows]), {
            "received": len(ROWS), "accepted": 0, "discarded": len(ROWS),
            "discarded_by_reason": {"missing_audit": len(ROWS)}})
        with self.assertRaisesRegex(RuntimeError, "Incomplete"):
            parse_output(ROWS, "", 1, locations, proofs, rejected, end)

    def test_physlib_sample_diagnostics(self):
        saved = (HERE / "run-out/out/lean.jsonl").read_text(encoding="utf-8").splitlines()
        errors = [json.loads(line) for line in saved[59:61]]
        self.assertEqual([m["pos"]["line"] for m in errors], [3, 6])
        self.assertIn("NormedAddCommGroup ℕ", errors[0]["data"])
        self.assertIn("Nat.toRealGroupElem", errors[1]["data"])
        _, locations, proofs, rejected, end = fixture()
        text_line = next(pos for pos, key in locations.items() if key == (0, "text"))
        diagnostics = [message(end, "information", DONE),
                       message(text_line, "information", TEXT_REJECTED + "printed_elaboration_error")]
        for pos, key in locations.items():
            if key in proofs:
                diagnostics.append(message(pos, "information", AUDIT + json.dumps(
                    {"proof": proofs[key], "constants": [], "blocked": [], "spine": True})))

        def parse(extra):
            return parse_output(ROWS, "\n".join(diagnostics + extra), 1, locations, proofs, rejected, end)

        with self.assertRaisesRegex(RuntimeError, "Lean error at line 3"):
            parse(saved[59:61])
        # The new Lean prelude reports the same diagnostic bodies at the export command.
        for error in errors:
            for endpoint in ("pos", "endPos"):
                error[endpoint]["line"] = text_line
        rows = parse(list(map(json.dumps, errors)))
        self.assertEqual(rows[0]["reason"], "text_command_error")
        self.assertEqual(rows[0]["verdict"], "не установлено")
        self.assertEqual(rows[0]["errors"]["text"], [m["data"].strip() for m in errors])
        self.assertTrue(all(d["reason"] is None for d in rows[0]["directions"].values()))
        self.assertIsNone(rows[5]["reason"])

    def test_context_candidate_and_proof_errors_are_local(self):
        translation = {"name": "p28FixtureRef", "id": "translation",
                       "file": "prelude.lean", "lean_type": "True"}
        rows = [ROWS[0], ROWS[1], translation, ROWS[5]]
        _, locations, proofs, rejected, end = build_source(rows, PRELUDE + FIXTURE, HERE, ("Lean",))
        positions = {key: pos for pos, key in locations.items()}
        output = [
            message(positions[0, "context"], "error", "context diagnostic"),
            message(positions[1, "candidate"], "error", "mutation diagnostic"),
            message(positions[2, "forward"], "error", "proof diagnostic"),
            message(end, "information", DONE),
        ]
        for stage in ("forward", "backward"):
            key = (3, stage)
            output.append(message(positions[key], "information", AUDIT + json.dumps(
                {"proof": proofs[key], "constants": [], "blocked": [], "spine": True})))
        results = parse_output(rows, "\n".join(output), 1, locations, proofs, rejected, end)
        self.assertEqual([r["reason"] for r in results],
                         ["context_error", "candidate_error", "lean_error", None])

    def test_summary_from_stub_process(self):
        data = {"rows": [ROWS[0], ROWS[-2], ROWS[-1], ROWS[6]], "prelude": PRELUDE + FIXTURE}
        _, locations, proofs, _, end = build_source(data["rows"], data["prelude"], HERE, ("Lean",))

        def lean_stub(command, **kwargs):
            log = kwargs["stdout"]
            print(message(end, "information", DONE), file=log)
            exported = [dict(data["rows"][0], lean_type="∀ (A B : Prop), B → A → A"),
                        dict(data["rows"][3], lean_type="∀ n : Nat, n ≤ 2 → n ≤ 3")]
            Path(kwargs["env"]["P28_CONTROLS_TEXT"]).write_text(
                "".join(json.dumps(row) + "\n" for row in exported))
            for pos, key in locations.items():
                if key == (1, "candidate"):
                    print(message(pos, "information", INAPPLICABLE), file=log)
                if key in ((0, "text"), (3, "text")):
                    print(message(pos, "information", EXPORTED), file=log)
                if key == (2, "text"):
                    print(message(pos, "information", TEXT_REJECTED + "printed_elaboration_error"), file=log)
                if key in proofs and key[0] != 1:
                    audit = {"proof": proofs[key], "constants": [], "blocked": [], "spine": True}
                    print(message(pos, "information", AUDIT + json.dumps(audit)), file=log)
            return subprocess.CompletedProcess(command, 0)

        with TemporaryDirectory(dir=HERE) as tmp, patch("runtime.subprocess.run", side_effect=lean_stub):
            out = Path(tmp)
            summary = run(data, out, HERE, ["lean-stub"], ("Lean",))
            self.assertEqual(json.loads((out / "summary.json").read_text()), summary)
            self.assertEqual(summary["counts"], counts([None, "mutation_inapplicable", None, None]))
            self.assertTrue(summary["results"][0]["control_ok"])
            self.assertEqual(summary["controls_text"], counts([None, "printed_elaboration_error", None]))
            strictness = summary["mutations"]["strictness"]
            self.assertEqual(strictness["generation"], counts(["mutation_inapplicable", None]))
            self.assertEqual(strictness["accepted_by_strict"], [
                {"id": ROWS[6]["id"], "name": ROWS[6]["name"]}])
            self.assertFalse(summary["results"][3]["control_ok"])
            exported = [json.loads(line) for line in (out / "controls_text.jsonl").read_text().splitlines()]
            self.assertEqual([row["id"] for row in exported], [ROWS[0]["id"], ROWS[6]["id"]])

        def lean_stub_with_export_error(command, **kwargs):
            lean_stub(command, **kwargs)
            pos = next(n for n, key in locations.items() if key == (0, "text"))
            print(message(pos, "error", "local export error"), file=kwargs["stdout"])
            return subprocess.CompletedProcess(command, 1)

        with TemporaryDirectory(dir=HERE) as tmp, patch(
            "runtime.subprocess.run", side_effect=lean_stub_with_export_error
        ):
            out = Path(tmp)
            summary = run(data, out, HERE, ["lean-stub"], ("Lean",))
            self.assertIsNone(summary["failure"])
            self.assertEqual(summary["results"][0]["reason"], "text_command_error")
            exported = [json.loads(line) for line in (out / "controls_text.jsonl").read_text().splitlines()]
            self.assertEqual([row["id"] for row in exported], [ROWS[6]["id"]])


def lean_roundtrip_diagnostic(lean):
    prelude = PRELUDE + FIXTURE + """
elab "p28FixtureLogged%" : term => do
  logError "roundtrip diagnostic"
  return mkConst ``True
def p28LoggedProp : Prop := True
theorem p28LoggedRef : p28LoggedProp := True.intro
open PrettyPrinter Delaborator in
@[delab app.p28LoggedProp] def p28LoggedPrint : Delab := `(term| p28FixtureLogged%)
"""
    rows = [{"id": "logged", "name": "p28LoggedRef", "label": "same",
             "lean_type": "p28_same% p28LoggedRef"}, ROWS[5]]
    with TemporaryDirectory(dir=HERE) as tmp:
        out = Path(tmp)
        summary = run({"rows": rows, "prelude": prelude}, out, HERE, [lean], ("Lean",))
        assert summary["failure"] is None, summary["failure"]
        logged, good = summary["results"]
        assert logged["errors"] == {"text": ["roundtrip diagnostic"]}, logged
        assert logged["reason"] == logged["text_reason"] == "text_command_error", logged
        assert good["control_ok"], good
        exports = [json.loads(line)["id"] for line in (out / "controls_text.jsonl").read_text().splitlines()]
        assert exports == [good["id"]], exports


def lean_fixture(lean):
    source, locations, proofs, rejected, end = fixture()
    out = HERE / "out"
    out.mkdir(exist_ok=True)
    path = out / "fixture.lean"
    path.write_text(source, encoding="utf-8")
    export = out / "fixture-controls_text.jsonl"
    proc = subprocess.run([lean, "--json", str(path)], text=True, stdout=subprocess.PIPE,
                          env=dict(os.environ, P28_CONTROLS_TEXT=str(export)),
                          stderr=subprocess.STDOUT, timeout=60)
    (out / "fixture.jsonl").write_text(proc.stdout, encoding="utf-8")
    rows = parse_output(ROWS, proc.stdout, proc.returncode, locations, proofs, rejected, end)
    print(json.dumps(counts([r["reason"] for r in rows]), ensure_ascii=False))
    cheat = rows[0]["directions"]["backward"]
    assert not rows[0]["errors"], rows[0]
    assert cheat["reason"] == "audit_blocked_constants" and "p28FixtureRef" in cheat["audit"]["blocked"], cheat
    assert not rows[0]["directions"]["forward"]["reason"], rows[0]
    assert all(r["control_ok"] for r in (*rows[1:3], rows[5])), rows
    for row, lemma in zip(rows[3:5], ("Eq.symm", "Iff.symm")):
        assert row["reason"] is None, row
        assert all(lemma in d["audit"]["constants"] for d in row["directions"].values()), row
    assert all(r["control_ok"] and r["text_reason"] is None for r in rows[6:-2]), rows[6:-2]
    assert rows[-2]["text_reason"] == "mutation_inapplicable", rows[-2]
    assert rows[-1]["text_reason"] == "printed_elaboration_error", rows[-1]
    exported = {r["id"]: r for r in map(json.loads, export.read_text().splitlines())}
    assert set(exported) == {r["id"] for r in rows[:-2]}, exported
    printed = {r["kind"]: r["lean_type"] for r in exported.values() if "kind" in r}
    assert set(printed) == set(MUTATIONS), printed
    assert "≤ 3" in printed["strictness"] and "3 <" in printed["swap_inequality"], printed
    assert "≤ 2" not in printed["drop_premise"] and "< 4" in printed["change_numeral"], printed
    assert "↔" not in printed["iff_to_imp"] and "¬" in printed["negate_conclusion"], printed
    assert all(r["name"] not in r["lean_type"] and "p28_" not in r["lean_type"] for r in exported.values()), exported
    lean_roundtrip_diagnostic(lean)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--lean":
        lean_fixture(sys.argv.pop())
        sys.argv.pop()
    unittest.main()
