"""Run the P11 and P28 CPU checks and extract P50 binders locally."""
import argparse
from pathlib import Path
import subprocess
from concurrent.futures import ThreadPoolExecutor

from build import BLOCKS, OUT, compile_binders, load, package, p11, prompts, write
from evaluate import verified_controls
from offline import HERE, environment

lean_batch = load('p11/lean_batch.py')
strict_check = load('p28/runtime.py')


def checks(folder, project, lean, env, module):
    lean_data = p11.read_json(folder / 'lean_batch.json')
    strict_data = p11.read_json(folder / 'strict_batch.json')
    lean_batch.check_revision(project, lean_data['physlib_commit'])
    command = (str(lean), '-j1')
    provenance = {'module': module, 'physlib_commit': lean_data['physlib_commit'],
                  'lean': subprocess.check_output([str(lean), '--version'], text=True).strip()}
    if folder.name == 'answers' and p11.read_json(folder.parent / 'controls/check_env.json') != provenance:
        raise ValueError('Answer checks must use the same Lean and imports as controls')
    prelude = (BLOCKS / 'p11/batch_prelude.lean').read_text()
    with ThreadPoolExecutor(max_workers=2) as pool:
        strict = pool.submit(strict_check.run, strict_data, folder / 'strict', project, command, modules=(module,), env=env)
        result = lean_batch.run_batch(lean_data, project, folder / 'lean', prelude, command=command, import_module=module, env=env)
        write(folder / 'lean/results.json', result)
        result = strict.result()
        if result['failure']:
            raise RuntimeError(result['failure'])
    write(folder / 'check_env.json', provenance)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', choices=['controls', 'prompts', 'answers'])
    for arg in ('project', 'mathlib', 'lean'):
        parser.add_argument(arg, type=lambda value: Path(value).resolve())
    parser.add_argument('--selected', action='store_true')
    opts = parser.parse_args()
    module = 'P50Imports' if opts.selected else 'Physlib'
    env = environment(opts.lean, opts.mathlib, HERE / 'work' / ('selected' if opts.selected else 'oleans'))
    tasks = p11.read_json(OUT / 'tasks.json')
    if opts.stage == 'prompts':
        lean_batch.check_revision(opts.project, p11.PHYS_REV)
        records = compile_binders(tasks, opts.lean, env, modules=(module,))
        contexts, omitted = prompts(tasks, records)
        counters = dict(tasks=len(tasks), premises_filtered=sum(r['premises'] for r in records.values()),
                        declarations_omitted=omitted, declarations_emitted=sum(
                            len(r['vars']['variables']) for r in contexts.values()))
        write(OUT / 'binder_counts.json', counters)
        plan = package(tasks, contexts)
        print({**counters, 'planned': len(plan), 'shards': 8})
    else:
        checks(OUT / opts.stage, opts.project, opts.lean, env, module)
        if opts.stage == 'controls':
            gate = verified_controls(OUT, tasks, freeze=True)
            print(dict(own_pass=sum(r['eligible'] for r in gate.values()), selected=len(gate),
                       foreign_accepted=sum(r['foreign']['accepted'] for r in gate.values()),
                       foreign_strict=0))
