"""Why the Z147 controller check alone is insufficient. Run with Lean 4.35.0."""
import os
import shutil
import tempfile
from build import CHECKER, ROOT, require, run
from pathlib import Path
from transfer import transfer, pack, program, v

def check():
    root = ROOT.parent/'rejected'/'Z147'
    old, n, _ = v.read_table((root/'reference.tm').read_bytes())
    rows = (root/'word.txt').read_text().splitlines()
    assert n == 147
    t = transfer(old, n)
    g = program(rows)
    _, stats = v.closure(t, n-1, g, v.masks(g))
    assert stats['phases'] == 3845
    print(f'The controller passes all {stats["phases"]} phases at its intended entry.')
    raw = pack(t)
    _, size, code = v.read_table(raw)
    assert size == 146
    with tempfile.TemporaryDirectory() as d:
        out = Path(d)
        (out/'machine.tm').write_bytes(raw)
        env = dict(os.environ, LEAN_PATH=d, LEAN_NUM_THREADS='1')
        shutil.copyfile(root/'Drift.lean', out/'Drift.lean')
        for name in ['Literal','Boot','Published','Drift']:
            file = name+'.lean'
            if name != 'Drift':
                src = (ROOT/'templates'/file).read_text().replace('@@STATES@@',str(size))
                (out/file).write_text(src.replace('@@PACKED@@',str(code)))
            log = run(CHECKER+['-o',name+'.olean',str(out/file)],out,env)
            require('sorryAx' not in log and 'uses `sorry`' not in log, name)
            print(log,end='')
        print(run(['leanchecker','--verbose','Literal','Boot','Published','Drift'],out,env),end='')
    print('Rejected. From step 434 the head moves one cell right at every step.')

if __name__ == '__main__':
    check()
