import ast
import base64
from contextlib import redirect_stdout
import gzip
import io
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import apply_refs
from build import (HERE, REASONS, SPLITS, corpus_rows, read_dev, read_rows, reference_batch,
                   split_modules, write_rows)
import review
import rules


class RuleTests(unittest.TestCase):
    def test_uninformative(self):
        for value in ('', '  ... ', '**TODO**', 'Helper lemma for the proof below.'):
            self.assertTrue(rules.uninformative(value))
        self.assertFalse(rules.uninformative('The group is compact.'))

    def test_named_reference(self):
        known = {'A.fooBar': {'A.fooBar'}, 'fooBar': {'A.fooBar'}, 'conj': {'A.conj'}}
        self.assertTrue(rules.refers_to_declaration('This follows from A.fooBar.', 'A.target', known))
        self.assertTrue(rules.refers_to_declaration('The operator `conj U` preserves the bracket.', 'A.target', known))
        self.assertTrue(rules.refers_to_declaration('See also `hidden` for the inequality.', 'A.target', known))
        self.assertFalse(rules.refers_to_declaration('The claim uses `i` and `x ≠ 0`.', 'A.target', known))
        self.assertFalse(rules.refers_to_declaration('The claim is `A.fooBar`.', 'A.fooBar', known))

    def test_compound_lean_name(self):
        for value in ('`Foo.bar`', '`sqrt_pos`', '`map_add x = y`', '``fooBar x``', '`x = f.z`'):
            self.assertTrue(rules.compound_lean_name(value))
        for value in ('`i`', '`n`', '`x ≠ 0`', '`x_i = y_0`', '`ℤ₂`'):
            self.assertFalse(rules.compound_lean_name(value))

    def test_short_description(self):
        self.assertTrue(rules.fewer_than_eight_words('The sum of two numbers is positive.'))
        self.assertFalse(rules.fewer_than_eight_words('The sum of two positive numbers is positive.'))

    def test_no_assertion(self):
        self.assertTrue(rules.no_assertion('A formula for the sum of positive numbers.'))
        for value in ('The function preserves the order.', '`x ≤ 0`', 'Сумма равна нулю.',
                      'The energy of the final configuration no greater than the bound.'):
            self.assertFalse(rules.no_assertion(value))

    def test_long_type(self):
        self.assertFalse(rules.long_type('λ' * 600))
        self.assertTrue(rules.long_type('λ' * 601))

    def test_near_duplicates(self):
        seen = {rules.type_key('∀ (a : ℕ), a = 1'): 'p49:one'}
        self.assertEqual(rules.near_duplicate('∀ (n : ℕ),\n n = 1', seen), 'p49:one')
        self.assertIsNone(rules.near_duplicate('∀ (n : ℕ), n = 0', seen))
        self.assertEqual(rules.type_key('∀ x : T, x.val = 0'), rules.type_key('∀ y : T, y.val = 0'))
        self.assertNotEqual(rules.type_key('∀ x : T, x.val = 0'), rules.type_key('∀ y : T, y.other = 0'))
        self.assertNotEqual(rules.type_key('Type u_1 → Type u_2'), rules.type_key('Type u_1 → Type u_1'))


class WorkflowTests(unittest.TestCase):
    def test_data_and_cpu_package(self):
        rows, rejected = (read_rows(HERE / file) for file in ('tasks_v2.jsonl', 'rejected.jsonl'))
        validation = split_modules(SPLITS, 'validation')
        expected = {'id', 'name', 'module', 'file', 'docstring_original', 'docstring', 'lean_type', 'area', 'flags'}
        references = rows + [r for r in rejected if r['reason'] == 'reference_not_elaborated']
        self.assertGreaterEqual(len(references), 100)
        self.assertTrue(all(set(r) == expected and r['module'] in validation for r in rows))
        self.assertTrue(all(r['reason'] in REASONS and r['module'] in validation for r in rejected))
        self.assertEqual(len({r['id'] for r in rows + rejected}), len(rows) + len(rejected))
        commit, (dev_names, dev_types, dev_docs) = read_dev()
        self.assertFalse(any(r['name'] in dev_names or rules.type_key(r['lean_type']) in dev_types
                             or r['docstring'].casefold() in dev_docs for r in rows))
        script = ast.parse((HERE / 'kaggle/kernel_script.py').read_text())
        payload = json.loads(base64.b64decode(ast.literal_eval(script.body[-1].body[0].value.args[0])))
        self.assertEqual(payload['batch'], reference_batch(references, commit))
        self.assertEqual(payload['prelude'], (HERE.parent / 'p11/batch_prelude.lean').read_text())
        metadata = json.loads((HERE / 'kaggle/kernel-metadata.json').read_text())
        self.assertEqual(metadata['id'], '[kaggle-user-3]/p49-refs')
        self.assertFalse(any(metadata[f'enable_{feature}'] for feature in ('gpu', 'tpu', 'internet')))

    def test_split_reader_skips_other_entries(self):
        with TemporaryDirectory(dir=HERE) as temp:
            splits = Path(temp) / 'splits.json'
            splits.write_bytes(b'{\n "other": [\n bad JSON\n ],\n "validation": [\n "Physlib.Yes"\n ]\n}\n')
            with self.assertRaises(ValueError):
                split_modules(splits, 'other')
            modules = split_modules(splits, 'validation')
            corpus = Path(temp) / 'corpus.gz'
            with gzip.open(corpus, 'wb') as stream:
                stream.write(b'{bad JSON,"module":"Physlib.Skip"}\n{"x":0,"module":"Physlib.Yes"}\n')
            self.assertEqual(list(corpus_rows(corpus, modules)), [{'x': 0, 'module': 'Physlib.Yes'}])

    def test_apply_refs_rejects_failed_and_is_repeatable(self):
        rows = read_rows(HERE / 'tasks_v2.jsonl')[:3]
        batch = reference_batch(rows, read_dev()[0])
        errors = ['failed to elaborate']
        result = {'batch_id': batch['batch_id'], 'results': [
            {'id': rows[0]['id'], 'accepted': True, 'reference_ok': True, 'reference_errors': []},
            {'id': rows[1]['id'], 'accepted': True, 'reference_ok': False, 'reference_errors': errors},
            {'id': rows[2]['id'], 'accepted': False, 'reference_ok': None, 'errors': errors},
        ]}
        with self.assertRaises(ValueError):
            apply_refs.decisions(batch, {**result, 'results': result['results'][:2]})
        with self.assertRaises(ValueError):
            apply_refs.decisions(batch, {**result, 'batch_id': 'different'})
        with TemporaryDirectory(dir=HERE) as temp, redirect_stdout(io.StringIO()):
            directory = Path(temp)
            tasks, rejected = directory / 'tasks_v2.jsonl', directory / 'rejected.jsonl'
            write_rows(tasks, rows)
            write_rows(rejected, [])
            apply_refs.apply(result, directory)
            self.assertEqual([r['flags']['lean_reference'] for r in read_rows(tasks)], ['verified'])
            self.assertEqual([r['reason'] for r in read_rows(rejected)], ['reference_not_elaborated'] * 2)
            before = [tasks.read_bytes(), rejected.read_bytes()]
            apply_refs.apply(result, directory)
            self.assertEqual([tasks.read_bytes(), rejected.read_bytes()], before)

    def test_review_contract_without_invoking_command(self):
        with TemporaryDirectory(dir=HERE) as temp, patch('review.subprocess.run') as command:
            directory = Path(temp)
            row = {'docstring': 'Text', 'lean_type': 'True', 'name': 'hidden'}
            verdict = {'verdict': 'unsure', 'reason': 'Ambiguity'}
            command.side_effect = lambda *args, **kwargs: (directory / 'response.json').write_text(json.dumps(verdict))
            self.assertEqual(review.review(row, 'Prompt', ['mock', '{output}'], directory, 1), verdict)
            self.assertNotIn('hidden', command.call_args.kwargs['input'])
            command.side_effect = None
            self.assertEqual(review.review(row, 'Prompt', ['mock', '{output}'], directory, 1),
                             {'error': 'invalid_model_response'})


if __name__ == '__main__':
    unittest.main()
