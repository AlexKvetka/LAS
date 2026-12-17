"""Exercise the standalone Kaggle script with stub tar and Lean subprocesses."""
import ast
import json
from pathlib import Path
import re
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from build import KERNEL_ID, PROFILE_NAMES, p15_payload, payload
from round1 import HERE, load

PACKAGE = HERE / "kaggle"
SCRIPT = PACKAGE / "kernel_script.py"


def diagnostic(line, severity, data):
    return json.dumps({"pos": {"line": line}, "severity": severity, "data": data})


class PackageTests(unittest.TestCase):
    def setUp(self):
        self.kernel = runpy.run_path(str(SCRIPT))
        entry = ast.parse(SCRIPT.read_text(encoding="utf-8")).body[-1]
        self.data = ast.literal_eval(entry.body[0].value)

    def test_frozen_inputs_and_offline_metadata(self):
        metadata = json.loads((PACKAGE / "kernel-metadata.json").read_text(encoding="utf-8"))
        self.assertEqual((metadata["id"], metadata["title"]), (KERNEL_ID, "p21-equiv-r1"))
        for setting in ("enable_gpu", "enable_tpu", "enable_internet"):
            self.assertIs(metadata[setting], False)
        self.assertEqual(metadata["kernel_sources"], ["[kaggle-user-3]/lean-cache-build"])
        self.assertEqual(metadata["code_file"], SCRIPT.name)

        _, rows, _, _, verdicts = load()
        expected = [key for key in rows if verdicts[key]["accepted"]]
        self.assertEqual(len(expected), 17)
        self.assertEqual([row["id"] for row in self.data["rows"]], expected)
        self.assertEqual([row["id"] for row in self.data["rows"] if not row["p11_reference_ok"]],
                         ["A-d02-r1-a2"])
        p15 = p15_payload()
        self.assertEqual(self.data["profiles"], [p for p in p15["profiles"] if p["name"] in PROFILE_NAMES])
        self.assertEqual(self.data, payload())

    def test_full_batch_and_all_profiles_use_stub_cache_and_lean(self):
        _, rows, _, _, verdicts = load()
        expected = [key for key in rows if verdicts[key]["accepted"]]
        files = {row["file"] for row in self.data["rows"]}
        calls = []

        def run(command, **kwargs):
            calls.append(command)
            if command[0] == "tar":
                return subprocess.CompletedProcess(command, 0)
            self.assertEqual(command[:5], ["lake", "env", "lean", "-DmaxErrors=1000000", "--json"])
            source = Path(command[-1]).read_text(encoding="utf-8").splitlines()
            proofs = []
            for line, code in enumerate(source, 1):
                if code.startswith("p15_prop p21_candidate_2 "):
                    print(diagnostic(line, "error", "fixture candidate did not elaborate"), file=kwargs["stdout"])
                if match := re.match(r"p15_prove (p21_(forward|backward)_\d+) :", code):
                    proof = match[1]
                    proofs.append(proof)
                    if proof == "p21_backward_0":
                        msg = diagnostic(line, "error", "fixture tactic failed")
                    else:
                        axioms = "depends on axioms: [propext, sorryAx]" if proof == "p21_backward_1" else "depends on axioms: [propext]"
                        msg = diagnostic(line, "information", f"'Fixture.{proof}' {axioms}")
                    print(msg, file=kwargs["stdout"])
            self.assertEqual(len(proofs), 2 * len(expected))
            self.assertIn("p15_reference% StandardModel.HiggsVec.contDiffOn_toRealGroupElem_toSU2", "\n".join(source))
            print(diagnostic(len(source), "information", self.kernel["DONE"]), file=kwargs["stdout"])
            return subprocess.CompletedProcess(command, 1)

        with tempfile.TemporaryDirectory(dir=HERE) as folder:
            root = Path(folder)
            inputs, project, out = root / "input", root / "physlib", root / "out"
            inputs.mkdir()
            (inputs / "lean_cache.tar.zst").touch()
            for file in files:
                source = project / file
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text("open scoped BigOperators\n", encoding="utf-8")
            with patch("subprocess.run", side_effect=run):
                self.kernel["kaggle_main"](self.data, inputs=inputs, out=out, project=project)
            self.assertEqual(calls[0][:3], ["tar", "--zstd", "-xf"])
            self.assertEqual(len(calls), 1 + len(PROFILE_NAMES))
            for name in PROFILE_NAMES:
                verdict = json.loads((out / name / "results.json").read_text(encoding="utf-8"))
                results = verdict["results"]
                self.assertEqual(verdict["batch_id"], self.data["batch_id"])
                self.assertEqual([row["id"] for row in results], expected)
                self.assertEqual([row["equivalent"] for row in results[:4]], [False, False, None, True])
                self.assertIn("sorryAx", results[1]["backward_errors"][0])
                self.assertTrue((out / name / "Round.lean").is_file())
                self.assertTrue((out / name / "lean.jsonl").is_file())
            summary = json.loads((out / "summary.json").read_text(encoding="utf-8"))
            self.assertEqual(summary["attempts"][3]["proved_by"], list(PROFILE_NAMES))
            self.assertEqual(summary["failed_profiles"], {})

    def test_missing_completion_or_audit_cannot_pass(self):
        parse = self.kernel["parse_output"]
        row = self.data["rows"][0]
        locations = {1: (0, "forward"), 2: (0, "backward")}
        proofs = {(0, "forward"): "p21_forward_0", (0, "backward"): "p21_backward_0"}
        done = diagnostic(3, "information", self.kernel["DONE"])
        with self.assertRaisesRegex(RuntimeError, "did not complete"):
            parse("", 0, locations, proofs, 3, [row])
        with self.assertRaisesRegex(RuntimeError, "Missing Lean axiom audit"):
            parse(done, 0, locations, proofs, 3, [row])
        bad_import = diagnostic(4, "error", "fixture import missing")
        with self.assertRaisesRegex(RuntimeError, "outside a check"):
            parse(done + "\n" + bad_import, 1, locations, proofs, 3, [row])


if __name__ == "__main__":
    unittest.main()
