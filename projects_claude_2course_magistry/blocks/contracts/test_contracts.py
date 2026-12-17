import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from contracts import HERE, assess, fixture, jsonl, next_input, validate
from run import run, validate_report


def python(script):
    return [sys.executable, '-B', '-c', script]


class ContractsTest(unittest.TestCase):
    def test_fixtures_and_default_run(self):
        for block in range(1, 8):
            for side in ('in', 'out'):
                with self.subTest(block=block, side=side):
                    rows = fixture(block, side)
                    self.assertIn(len(rows), range(3, 8))
                    validate(block, side, rows)
        for batch in fixture(7, 'in'):
            self.assertEqual(batch['in'], fixture(batch['block'], 'in'))
            self.assertEqual(batch['out'], fixture(batch['block'], 'out'))
        report = run(fixture(1, 'in'), {})
        self.assertEqual(report['steps'], fixture(7, 'out'))
        self.assertEqual(report['counts']['5']['discarded_by_reason'],
                         {'strict_unknown': 1, 'typecheck_failed': 1})
        self.assertEqual(report['counts']['6']['discarded_by_reason'], {'unproven': 3})
        self.assertEqual(report['proof_counts'], {
            'meaning_checked': {'proved': 0, 'closed_by_library': 0},
            'meaning_unchecked': {'proved': 1, 'closed_by_library': 0},
        })

    def test_selection_requires_strict_equivalence_only_with_reference(self):
        history = fixture(7, 'in')[:5]
        checks = history[4]
        expected = fixture(6, 'in')
        no_reference = expected[-1]['step_id']
        self.assertEqual(expected[-1]['attempt_id'], f'{no_reference}/a2')
        self.assertEqual(next_input(history), expected)
        for strict in ('unknown', False):
            with self.subTest(strict=strict):
                checks['out'][0].update(strict_equivalent=strict, judge='same')
                checks['out'][-2].update(strict_equivalent=strict, judge='different')
                self.assertEqual(next_input(history), expected[1:])
                report = run(fixture(1, 'in'), {
                    '5': python(f'print({jsonl(checks["out"])!r}, end="")'),
                })
                self.assertFalse(report['steps'][0]['meaning_checked'])
                self.assertEqual(report['steps'][-1]['status'], 'proved')
                self.assertFalse(report['steps'][-1]['meaning_checked'])

    def test_strict_equivalence_without_reference_is_a_contract_error(self):
        rows = fixture(5, 'out')
        rows[-1]['strict_equivalent'] = True
        with self.assertRaisesRegex(ValueError, 'requires a reference_name'):
            assess(5, fixture(5, 'in'), rows)

    def test_judge_does_not_change_selection_or_meaning_checked(self):
        checks = fixture(5, 'out')
        checks[0]['judge'] = 'different'
        checks[-2]['judge'] = 'same'
        report = run(fixture(1, 'in'), {'5': python(f'print({jsonl(checks)!r}, end="")')})
        baseline = fixture(7, 'out')
        for step, expected in zip(report['steps'], baseline):
            self.assertEqual(step['status'], expected['status'])
            self.assertEqual(step['meaning_checked'], expected['meaning_checked'])

    def test_links_and_duplicate_ids(self):
        docs, steps = fixture(1, 'in'), fixture(1, 'out')
        for broken in ('', 'source:unknown'):
            changed = dict(steps[0], doc_id=broken, step_id=f'{broken}/step')
            with self.subTest(doc_id=broken), self.assertRaises(ValueError):
                assess(1, docs, [changed])
        with self.assertRaisesRegex(ValueError, 'Duplicate'):
            validate(1, 'out', [steps[0], steps[0]])
        inputs, outputs = fixture(2, 'in'), fixture(2, 'out')
        outputs[0]['symbols'][0]['defined_in_step'] = inputs[0]['doc_id'] + '/absent'
        with self.assertRaisesRegex(ValueError, 'Dangling'):
            assess(2, inputs, outputs)
        outputs = fixture(5, 'out')
        outputs[0]['attempt_id'] += '-absent'
        with self.assertRaisesRegex(ValueError, 'dangling'):
            assess(5, fixture(5, 'in'), outputs)

    def test_configured_command_and_losses(self):
        docs = fixture(1, 'in')
        no_results = python('import sys; sys.stdin.read()')
        report = run(docs, {'3': no_results})
        self.assertEqual(report['counts']['3']['discarded_by_reason'], {'missing_output': len(docs)})
        self.assertEqual([(r['status'], r['lost_at'], r['meaning_checked']) for r in report['steps']],
                         [('abstain', 3, False)] * len(docs))
        rows = fixture(6, 'out')
        rows[0].update(status='closed_by_library', proof=None)
        rows[-1].update(status='closed_by_library', proof=None)
        report = run(docs, {'6': python(f'print({jsonl(rows)!r}, end="")')})
        self.assertEqual(report['steps'][0]['status'], 'closed_by_library')
        self.assertIsNone(report['steps'][0]['lost_at'])
        self.assertEqual(report['proof_counts'], {
            'meaning_checked': {'proved': 0, 'closed_by_library': 1},
            'meaning_unchecked': {'proved': 0, 'closed_by_library': 1},
        })
        reports = fixture(7, 'out')
        for row in reports:
            del row['lost_at']
            row['meaning_checked'] = not row['meaning_checked']
        report = run(docs, {'7': python(f'print({jsonl(reports)!r}, end="")')})
        self.assertEqual(report['steps'], fixture(7, 'out'))

    def test_reports_require_status_and_preserve_attempts(self):
        history = fixture(7, 'in')
        reports = fixture(7, 'out')
        reports[0]['attempts'].pop()
        with self.assertRaisesRegex(ValueError, 'unknown attempt'):
            validate_report(history, reports)
        reports = fixture(7, 'out')
        del reports[0]['status']
        with self.assertRaisesRegex(ValueError, 'Invalid status'):
            validate_report(history, reports)

    def test_refutation_is_preserved_and_counted_separately(self):
        rows = fixture(6, 'out')
        rows[0].update(status='refuted', proof='proof of negation')
        report = run(fixture(1, 'in'), {'6': python(f'print({jsonl(rows)!r}, end="")')})
        step = report['steps'][0]
        self.assertEqual((step['status'], step['proof'], step['lost_at']),
                         ('refuted', 'proof of negation', None))
        self.assertEqual(report['refuted_count'], 1)
        self.assertEqual(report['proof_counts'], run(fixture(1, 'in'), {})['proof_counts'])
        for block, row in ((6, rows[0]), (7, step)):
            for invalid in (dict(row, proof=None), dict(row, proof='  '),
                            {k: v for k, v in row.items() if k != 'proof'}):
                with self.subTest(block=block, proof=invalid.get('proof')):
                    with self.assertRaisesRegex(ValueError, 'Invalid proof'):
                        validate(block, 'out', [invalid])

    def test_cli_nonzero_on_dangling_reference_and_missing_step(self):
        with TemporaryDirectory(dir=HERE) as directory:
            config = Path(directory) / 'config.json'
            for block, command, expected in (
                ('7', python('pass'), 'step status'),
                ('5', python(f'print({json.dumps(dict(fixture(5, "out")[0], attempt_id=""))!r})'),
                 'Invalid attempt_id'),
            ):
                with self.subTest(block=block):
                    config.write_text(json.dumps({block: command}), encoding='utf-8')
                    result = subprocess.run([sys.executable, '-B', 'run.py', '--config', str(config)],
                                            cwd=HERE, capture_output=True, text=True)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(expected, result.stderr)


if __name__ == '__main__':
    unittest.main()
