import ast
from collections import Counter
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import build
from report import table
import runtime


class StubTests(unittest.TestCase):
    def test_package_preserves_inputs_and_checker(self):
        script = (build.HERE / "kaggle/kernel_script.py").read_text(encoding="utf-8")
        checker = (build.P28 / "runtime.py").read_text(encoding="utf-8")
        self.assertTrue(script.startswith(checker))
        call = ast.parse(script).body[-1].body[0].value
        data = json.loads(ast.literal_eval(call.args[0].args[0]))
        self.assertEqual(data["prelude"], (build.P28 / "prelude.lean").read_text(encoding="utf-8"))
        expected = [row["id"] for n in (1, 2, 3) for row in
                    build.read_json(build.RUN / f"round-{n}/results.json")["results"]
                    if row["accepted"] is True]
        self.assertCountEqual([row["id"] for row in data["rows"] if "label" not in row], expected)
        self.assertEqual(Counter(row["label"] for row in data["rows"] if "label" in row),
                         {"same": 5, "corrupt": 5, "other_true": 5})

    def test_rejects_changed_answer(self):
        answers = build.read_jsonl(build.RUN / "round-1/answers.jsonl")
        answers[0]["lean_type"] = "False"
        with patch.object(build, "read_jsonl", return_value=answers):
            with self.assertRaisesRegex(ValueError, "Inconsistent inputs"):
                build.load_round(build.RUN, 1)

    def test_stub_lean_to_summary_and_task_counts(self):
        ids = ["A-d01-r1-a1", "A-d01-r1-a2", "B-d03-r1-a1", "B-d03-r2-a1",
               "C-d04-r3-a1"]
        rows = [{"id": key, "name": "fixture", "file": "Fixture.lean", "lean_type": "True"}
                for key in ids]
        rows.append(dict(rows[0], id="control-01-same", label="same", lean_type="p28_same% fixture"))
        data = {"rows": rows, "prelude": ""}

        def lean_stub(command, *, stdout, env, **kwargs):
            def emit(line, text):
                print(json.dumps(dict(pos={"line": line}, severity="information", data=text)), file=stdout)

            for pos, key in locations.items():
                if key in proofs:
                    blocked = key in {(0, "backward"), (4, "forward")}
                    emit(pos, runtime.AUDIT + json.dumps(dict(proof=proofs[key], constants=[],
                                                             blocked=["fixture"] if blocked else [],
                                                             spine=True)))
                elif key[1] == "text":
                    emit(pos, runtime.EXPORTED)
            emit(end, runtime.DONE)
            Path(env["P28_CONTROLS_TEXT"]).write_text(json.dumps(rows[-1]) + "\n", encoding="utf-8")
            return SimpleNamespace(returncode=0)

        with TemporaryDirectory(dir=build.HERE) as directory, patch.object(runtime, "source_opens", return_value=[]):
            folder = Path(directory)
            _, locations, proofs, _, end = runtime.build_source(rows, "", folder, ("Lean",))
            with patch.object(runtime.subprocess, "run", side_effect=lean_stub), redirect_stdout(io.StringIO()):
                summary = runtime.run(data, folder, folder, ["lean"], ("Lean",))
            self.assertEqual(build.read_json(folder / "summary.json"), summary)
        self.assertEqual(summary["groups"]["translations"]["accepted"], 3)
        self.assertEqual(table(summary).splitlines()[2:], [
            "| A | 1 / 1 | 0 / 0 | 0 / 0 | 1 / 1 |",
            "| B | 1 / 1 | 1 / 1 | 0 / 0 | 1 / 1 |",
            "| C | 0 / 0 | 0 / 0 | 1 / 0 | 1 / 0 |",
        ])
        self.assertIn("| A | 1 / —", table(dict(summary, failure="Lean failed")))


if __name__ == "__main__":
    unittest.main()
