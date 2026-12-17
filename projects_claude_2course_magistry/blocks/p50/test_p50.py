import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from build import BLOCKS, HERE, compile_binders, leak, load_selection, package, p11, prompts, write
from evaluate import batches, control_rows, eligibility, results, summarize
from run_cpu import lean_batch, strict_check

LEAN = os.environ.get('P50_TEST_LEAN')


class Tests(unittest.TestCase):
    def test_sample(self):
        tasks, counts = load_selection()
        self.assertEqual((len(tasks), counts['self_reviewed'], counts['self_selected']), (40, 14, 13))
        self.assertEqual(counts['self_duplicate'], ['p49:gradient_coord'])
        self.assertEqual(len({r['docstring'] for r in tasks}), 40)
        self.assertEqual(tasks, load_selection()[0])
        self.assertEqual(len(control_rows(tasks)), 80)

    def test_prompt_projection(self):
        task = {'id': 'p49:secretClaim', 'name': 'secretClaim', 'docstring': 'An English claim.',
                'lean_type': '∀ (n : Nat), n > 1 → n > 0'}
        forbidden = ['n > 1', 'n > 0']
        records = {'secretClaim': {'vars': ['(n : Nat)', '(x : Fin (if n > 1 then 1 else 2))'],
                                   'withheld': forbidden, 'omitted': 0}}
        contexts, omitted = prompts([task], records)
        both = contexts[task['id']]
        self.assertEqual(omitted, 1)
        self.assertEqual(both['plain'], {'context': [], 'docstring': task['docstring']})
        self.assertEqual(both['vars']['variables'], ['(n : Nat)'])
        with self.assertRaises(ValueError):
            prompts([{**task, 'docstring': 'The lemma secretClaim.'}], records)
        tasks = [{**task, 'id': f't{i}'} for i in range(4)]
        with TemporaryDirectory(dir=HERE) as temp:
            root = Path(temp)
            plan = package(tasks, {r['id']: both for r in tasks}, root)
            self.assertEqual(len(plan), 8)
            seeds = {}
            for path in sorted(root.glob('shards/*/kernel_script.py')):
                scope = {"__file__": str(path)}
                exec(compile(path.read_text(), str(path), 'exec'), scope)
                data = scope['INPUTS']
                row, = data['rows']
                self.assertNotIn('task_id', row)
                self.assertEqual(data['meta']['generation_params']['max_new_tokens'], 6144)
                self.assertIn('run_shard(INPUTS, batch=1)', path.read_text())
                prompt = scope['build_prompt'](TextRenderer(), row['prompt'])
                self.assertFalse(leak(prompt, task['name'], forbidden))
                self.assertEqual("(n : Nat)" in prompt, "-vars-" in row["id"])
                seeds.setdefault(row['id'].split('-')[1], set()).add(data['meta']['seeds'][row['id']])
            self.assertTrue(all(len(values) == 1 for values in seeds.values()))

    def test_gate_and_paired_report(self):
        tasks = [{'id': a, 'self_contained': a != 'c'} for a in 'abc']
        plan = [dict(id=f'{a}-{arm}', task_id=a, arm=arm) for a in 'abc' for arm in ('plain', 'vars')]
        passed = {'accepted': True, 'strict': True}
        failed = {'accepted': True, 'strict': False}
        controls = {f'{kind}-0{i}': passed if kind == 'own' and i != 2 else failed
                    for kind in ('own', 'foreign') for i in range(1, 4)}
        gate = eligibility(tasks, controls)
        answers = {r['id']: passed if r['arm'] == 'vars' else failed for r in plan}
        report = summarize(tasks, plan, gate, answers)
        self.assertEqual(report['all']['strict']['plain']['N'], 2)
        self.assertEqual(report['self_contained']['excluded'], 1)
        self.assertEqual(report['self_contained']['strict']['vars_minus_plain'],
                         {'pairs': 1, 'delta': 1, 'ci95': [1, 1]})
        with self.assertRaises(ValueError):
            summarize(tasks, plan, gate, {})
        with self.assertRaises(ValueError):
            eligibility(tasks, {**controls, 'foreign-01': passed})

    @unittest.skipUnless(LEAN, 'set P50_TEST_LEAN for Lean integration')
    def test_lean_binders(self):
        with TemporaryDirectory(dir=HERE) as temp:
            folder = Path(temp)
            lean = Path(LEAN)
            fixture = folder / 'Fixture.lean'
            fixture.write_text('''
set_option linter.unusedVariables false
class ProofClass (n : Nat) : Prop where
  proof : n > 2
theorem hidden (n : Nat) (p : Prop) [Decidable p]
    [ProofClass n] (h : n > 3) (x : Fin (if n > 3 then 1 else 2)) : n > 1 := by omega
theorem simple (n : Nat) (h : n > 3) : n > 1 := by omega
theorem other : (0 : Nat) ≠ 1 := Nat.zero_ne_one
''')
            import subprocess
            subprocess.run([str(lean), '-o', str(folder / 'Fixture.olean'), str(fixture)], check=True)
            env = {**os.environ, 'LEAN_PATH': str(folder)}
            result = compile_binders([{'name': 'hidden'}], lean, env, ('Fixture',), folder)['hidden']
            text = ' '.join(result['vars'])
            self.assertIn('(n : Nat)', text)
            self.assertIn('(p : Prop)', text)
            self.assertIn('Decidable p', text)
            self.assertNotIn('ProofClass', text)
            self.assertNotIn('n > 3', text)
            self.assertNotIn('n > 1', text)
            self.assertEqual((result['premises'], result['omitted']), (2, 1))
            tasks = [
                {'id': 'simple', 'name': 'simple', 'file': 'Fixture.lean', 'area': 'a',
                 'lean_type': '∀ (n : Nat), n > 3 → n > 1'},
                {'id': 'other', 'name': 'other', 'file': 'Fixture.lean', 'area': 'b',
                 'lean_type': '(0 : Nat) ≠ 1'},
            ]
            batches(control_rows(tasks), folder)
            batch = p11.read_json(folder / 'lean_batch.json')
            prelude = (BLOCKS / 'p11/batch_prelude.lean').read_text()
            acceptance = lean_batch.run_batch(batch, folder, folder / 'lean', prelude,
                                              command=(str(lean),), import_module='Fixture', env=env)
            write(folder / 'lean/results.json', acceptance)
            strict = p11.read_json(folder / 'strict_batch.json')
            strict_check.run(strict, folder / 'strict', folder, (str(lean),), modules=('Fixture',), env=env)
            gate = eligibility(tasks, results(folder))['simple']
            self.assertTrue(gate['eligible'])
            self.assertTrue(gate['foreign']['accepted'])
            self.assertFalse(gate['foreign']['strict'])



class TextRenderer:
    def apply_chat_template(self, messages, **kwargs):
        return '\n'.join(row['content'] for row in messages)


if __name__ == '__main__':
    unittest.main()
