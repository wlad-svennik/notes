"""Build a local Lean dependency closure with one log per module."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess

IMPORT = re.compile(r'^(?:public )?(?:meta )?import ([\w.]+)', re.MULTILINE)


def build(modules, jobs=3):
    deps = {}

    def visit(name):
        if name in deps or name in ('Std', 'Init') or name.startswith('Lean.'):
            return
        deps[name] = set()
        for child in IMPORT.findall(Path(name.replace('.', '/') + '.lean').read_text()):
            visit(child)
            if child in deps:
                deps[name].add(child)

    for name in modules:
        visit(name)
    graph = TopologicalSorter(deps)
    graph.prepare()
    os.environ['LEAN_PATH'] = str(Path.cwd())

    def compile_one(name):
        source = Path(name.replace('.', '/') + '.lean').resolve()
        log = Path(name + '.log')
        args = ['lean', '-j1', '-DElab.async=false', '-o', source.with_suffix('.olean'), source]
        with log.open('w') as out:
            result = subprocess.run(args, stdout=out, stderr=subprocess.STDOUT)
        if result.returncode or "uses 'sorry'" in log.read_text() or 'sorryAx' in log.read_text():
            print(log.read_text()[-2500:], flush=True)
            raise RuntimeError(name)
        print(name, flush=True)
        return name

    with ThreadPoolExecutor(jobs) as pool:
        active = set()
        while graph.is_active():
            for name in graph.get_ready():
                active.add(pool.submit(compile_one, name))
            done, active = wait(active, return_when=FIRST_COMPLETED)
            for f in done:
                graph.done(f.result())
