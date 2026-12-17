"""Build local Physlib modules against precompiled Mathlib, without Lake downloads."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent


def environment(lean, mathlib, out):
    libs = [out, mathlib / '.lake/build/lib/lean',
            *sorted(mathlib.glob('.lake/packages/*/.lake/build/lib/lean'))]
    return {**os.environ, 'LEAN_PATH': os.pathsep.join(map(str, libs)),
            'PATH': str(lean.parent) + os.pathsep + os.environ['PATH'],
            'TMPDIR': str(out)}


def build(project, mathlib, lean, jobs, modules, out):
    graph = TopologicalSorter()
    sources = {}

    def add(module):
        if module in sources:
            return
        path = project.joinpath(*module.split('.')).with_suffix('.lean')
        if not path.is_file():
            return
        sources[module] = path
        deps = []
        for dep in re.findall(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)',
                              path.read_text(), re.M):
            add(dep)
            if dep in sources:
                deps.append(dep)
        graph.add(module, *deps)

    for module in modules:
        add(module)
        if module not in sources:
            raise ValueError(f'Missing module {module}')
    graph.prepare()
    out.mkdir(parents=True, exist_ok=True)
    env = environment(lean, mathlib, out)
    def compile_module(module):
        target = out.joinpath(*module.split('.')).with_suffix('.olean')
        if target.is_file():
            return
        target.parent.mkdir(parents=True, exist_ok=True)
        run = subprocess.run([str(lean), '--root=' + str(project), '-j1', '-Dweak.says.verify=true',
                              '-o', str(target), str(sources[module])], cwd=HERE, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if run.returncode:
            target.unlink(missing_ok=True)
            raise RuntimeError(f'{module}: {run.stdout}')
    from concurrent.futures import FIRST_COMPLETED, wait
    pending = {}
    ready = []
    done = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            ready.extend(graph.get_ready())
            while ready and len(pending) < jobs:
                module = ready.pop(0)
                pending[pool.submit(compile_module, module)] = module
            completed, _ = wait(pending, return_when=FIRST_COMPLETED)
            for future in completed:
                future.result()
                graph.done(pending.pop(future))
                done += 1
                if done % 25 == 0 or done == len(sources):
                    print(f'Physlib {done}/{len(sources)}', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('project', 'mathlib', 'lean'):
        parser.add_argument(arg, type=lambda value: Path(value).resolve())
    parser.add_argument('modules', nargs='*', default=['Physlib'])
    parser.add_argument('-j', type=int, default=4)
    parser.add_argument('--selected', action='store_true')
    opts = parser.parse_args()
    out = HERE / 'work/oleans'
    modules = opts.modules
    if opts.selected:
        from build import p11, OUT
        modules = sorted({r['module'] for r in p11.read_json(OUT / 'tasks.json')})
        out = HERE / 'work/selected'
    build(opts.project, opts.mathlib, opts.lean, opts.j, modules, out)
    if opts.selected:
        fixture = HERE / 'work/P50Imports.lean'
        fixture.write_text('\n'.join(f'import {m}' for m in modules) + '\n')
        subprocess.run([str(opts.lean), '-j1', '-o', str(out / 'P50Imports.olean'), str(fixture)],
                       env=environment(opts.lean, opts.mathlib, out), check=True)
