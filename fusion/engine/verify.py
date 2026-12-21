"""Rebuild the Fusion machines and check paper, compiler and physical wiring."""
import argparse
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re
import runpy
import subprocess
import sys

from assemble import build, encode
from check import closure, compile_rows, data_cases, engine, masks, read_table, startup

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


@dataclass(frozen=True)
class Case:
    states: int
    lengths: tuple[int, ...]
    steps: int
    instructions: int
    phases: int
    wiring: str


# In the same order as the three postfix programs in the paper.
CASES = {
    'PA140': Case(140, (13, 23, 23, 15, 16, 11, 16, 16), 432506, 1928, 2833, 'routes.py'),
    'Z2_141': Case(141, (29, 23, 15, 11, 16, 16, 13, 16), 438470, 1984, 2915, 'routes.py'),
    'ZF147': Case(147, (42, 23, 15, 11, 16, 16, 16, 13), 438470, 2132, 3132, 'matching.py'),
}


def verify_graph(table, size):
    assert set(table) == {(q, b) for q in range(size) for b in (0, 1)}
    assert {k: v for k, v in table.items() if v[2] == size} == {(44, 0): (0, -1, size)}
    seen, todo = {0}, [0]
    while todo:
        q = todo.pop()
        if q == size:
            continue
        for b in (0, 1):
            target = table[q, b][2]
            if target not in seen:
                seen.add(target)
                todo.append(target)
    assert seen == set(range(size + 1))


def replay(folder, spec, printed):
    word = runpy.run_path(str(folder/'formulas.py'))['word']
    assert list(enumerate(word, 1)) == printed, 'Paper and equations disagree'
    db = [list(enumerate(line.split())) for line in (folder/'options.txt').read_text().splitlines()]
    table, rows = build((folder/'selected.layout').read_text(), db)
    assert rows == word and ('\n'.join(rows)+'\n').encode() == (folder/'word.txt').read_bytes()
    assert tuple(map(len, rows)) == spec.lengths
    # Common eight-row entry and return edges in the 130-state template.
    table.update({(67, 0): (1, -1, 10), (67, 1): (0, -1, 66), (66, 1): (1, 1, 58)})
    raw = encode(table)
    assert raw == (folder/'machine.tm').read_bytes(), 'Regenerated transition table differs'
    print('Table SHA-256', sha256(raw).hexdigest())
    table, size, _ = read_table(raw)
    assert size == spec.states and len(table) == 2*size
    verify_graph(table, size)
    print('States', size, 'transitions', len(table), 'halt edge', (44, 0), table[44, 0])
    print('Row lengths', list(spec.lengths), 'total', sum(spec.lengths))
    print('Startup', startup(table, size, spec.steps))
    print('Engine rewrites', engine(table), 'register tests', data_cases(table, size))
    graph = compile_rows(rows)
    digits, stats = closure(table, size, graph, masks(graph))
    assert len(digits) == spec.instructions and stats['phases'] == spec.phases
    assert stats['halt_routes'] == 1
    print('Controller', stats, flush=True)


def verify(name, printed):
    spec = CASES[name]
    folder = ROOT/'machines'/name

    def run(script, *args):
        subprocess.run([sys.executable, '-B', script, *args], cwd=folder, check=True)

    if name == 'ZF147':
        run(folder/'compare.py')
    replay(folder, spec, printed)
    args = ('machine.tm', 'word.txt', HERE/'ZF_Fusion_157.tm')
    run(HERE/'crosscheck.py', *args)
    run(HERE/'command_tests.py')
    run(HERE/'negative.py', *args)
    run(HERE/spec.wiring)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cases', nargs='*', help='One or more of ' + ', '.join(CASES))
    names = parser.parse_args().cases or list(CASES)
    source = (ROOT/'paper'/'Fusion_Three_Theories.tex').read_text()
    words = [(int(i), line) for i, line in re.findall(r'^([1-8]) & ([ABCZ+*]+) ', source, re.M)]
    assert len(words) == 8*len(CASES)
    for name in names:
        if name not in CASES:
            parser.error(f'Unknown machine {name!r}')
        start = 8 * list(CASES).index(name)
        verify(name, words[start:start+8])
