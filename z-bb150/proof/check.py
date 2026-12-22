"""Z150 clean verification. Reuse the repository's Fusion engine without editing it."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CASE = HERE.parent
ENGINE = CASE.parent / 'fusion' / 'proof'
SHARED = ENGINE / 'model'
sys.path.insert(0, str(ENGINE))
import build

MODULES = """Points World Tests Axes Definable Maximal Common Valuation RowTruth Assignment
PrefixRows Tables Storage Small Codes Fields Bisim Bundle ZSyntax ZAxioms SetValues
Schemas Power Orbit Comparable Inductive FromMachine Transfer Converse""".split()
REQUIRED = """Points.asWritten Points.storagePoint Points.literal_halts
FusionModel.Sep.slices Internal.cover Internal.storage Internal.relations
Internal.uniform Internal.power Internal.Seed.minimal Internal.compareBounds
Internal.totalSmall Internal.seed Internal.infinity Internal.model
Zermelo.sound Zermelo.no_refutation FusionModel.from_nonhalt
FusionModel.refutation_halts FusionModel.Tables.rows FusionModel.has_valuation
FusionModel.runs_forever FusionModel.halts_iff_refutation FusionModel.literal_iff
FusionModel.popwip_iff_refutation FusionModel.small_model_iff FusionModel.consistent
FusionModel.verified150""".split()


def check_model(dst):
    for name in ('machine.tm', 'word.txt'):
        build.require((CASE/'machine'/name).read_bytes() == (dst/'source'/name).read_bytes(),
                      'Input mismatch in ' + name)
    work = dst/'transfer'
    work.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(dst/'olean')]),
               LEAN_NUM_THREADS='1')
    digest = hashlib.sha256()
    for name in MODULES:
        file = name+'.lean'
        src = HERE/file
        if not src.is_file():
            src = SHARED/'prefix'/file if name in ('Axes', 'PrefixRows') else SHARED/file
        shutil.copyfile(src, work/file)
        digest.update((file+'\n').encode())
        digest.update((work/file).read_bytes())
    build.require({p.stem for p in HERE.glob('*.lean')} <= set(MODULES),
                  'Unused local Lean file')
    print('Model modules:', len(MODULES))
    print('Model source digest:', digest.hexdigest())
    reports = {}
    for name in MODULES:
        print('Checking', name, flush=True)
        out = build.run(build.CHECKER + ['-o', name+'.olean', str(work/(name+'.lean'))],
                        work, env)
        print(out, end='')
        build.require('sorryAx' not in out and 'declaration uses `sorry`' not in out, name)
        for line in out.splitlines():
            dep = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
            free = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            if dep:
                reports[dep[1]] = set(dep[2].split(', '))
            elif free:
                reports[free[1]] = set()
    for name in REQUIRED:
        build.require(name in reports and reports[name] <= build.ALLOWED,
                      f'Axiom audit failed for {name}: {reports.get(name)}')
    build.require(not reports['Points.asWritten'], 'Expected definitional row equality')
    print('Model axiom audit passed.', flush=True)
    replay = build.run(['leanchecker', '--verbose', *MODULES], work, env)
    build.require(set(MODULES) <= set(re.findall(r'^replaying (\w+)$', replay, re.M)),
                  'Incomplete kernel replay')
    print(replay, end='')
    print(f'Kernel replay passed for all {len(MODULES)} model modules.')
    print('PASS Z150')


def check(dst):
    version = subprocess.check_output(['lean', '--version'], cwd=ENGINE, text=True).strip()
    build.require('version 4.35.0,' in version, 'Use the release in fusion/proof/lean-toolchain')
    build.verify(CASE/'machine', dst, version)
    check_model(dst)


if __name__ == '__main__':
    build.require(__debug__, 'Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, help='Keep a fresh build at this path')
    args = parser.parse_args()
    if args.out:
        check(args.out.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            check(Path(tmp)/'Z150')
