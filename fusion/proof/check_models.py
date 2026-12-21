"""Check the point-model transfers against the compiled literal machine modules."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
CASES = ('PA140','Z2_141','ZF145')
ARITH = ['Iteration','Arithmetic','ArithSyntax','Interpret']
EXTRA = {
    'PA140': ARITH + ['Ranges'],
    'Z2_141': ARITH + ['Paths'],
    'ZF145': ['Small','Codes','Fields','Bisim','Bundle','ZFSyntax','ZFAxioms',
              'SetValues','Schemas','Power150','Inductive150','FromMachine'],
}
CONVERSE = {
    'PA140': ['SuffixRows','Dictionary'],
    'Z2_141': ['PrefixRows','Orbit'],
    'ZF145': ['PrefixRows','Tables'],
}
EXPECTED = {
    'PA140': ['FusionModel.Sep.prescribe','FusionModel.Sep.labels','Internal.Ranges.iteration',
              'FusionModel.Dictionary.rows','FusionModel.verified140'],
    'Z2_141': ['FusionModel.Sep.twice','Internal.Paths.iteration','Internal.Paths.subsets',
               'FusionModel.Orbit.rows','FusionModel.verified141'],
    'ZF145': ['FusionModel.Sep.uniform','Internal.collect','Internal.model','ZF150.no_refutation',
              'FusionModel.Tables.rows','FusionModel.verified145'],
}

def verify_model(case, inputs, dst):
    if case not in CASES:
        raise ValueError(f'No model adapter for {case}')
    for file in ['machine.tm','word.txt']:
        if (inputs/file).read_bytes() != (dst/'source'/file).read_bytes():
            raise ValueError(f'Stale machine input: {file}')
    root = ROOT/'model'
    src = dst/'transfer'
    src.mkdir()
    axis = 'suffix' if case == 'PA140' else 'prefix'
    modules = ['Points','World','Tests','Axes','Definable','Maximal','Common','Valuation',
               'Storage',*EXTRA[case],'Transfer','RowTruth','Assignment',*CONVERSE[case],'Converse']
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(src),str(dst/'olean')]),
               LEAN_NUM_THREADS='1')
    def run(cmd):
        res = subprocess.run(cmd, cwd=src, env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if res.returncode:
            raise SystemExit(f'{cmd} failed\n{res.stdout[-5000:]}')
        return res.stdout
    audit = []
    print(f'Verifying model transfer for {case}', flush=True)
    with (dst/'model.sha256').open('w') as manifest:
        for mod in modules:
            file = mod+'.lean'
            paths = [inputs/file] if mod == 'Points' else [
                d/file for d in [root,root/axis,root/case] if (d/file).is_file()]
            if len(paths) != 1:
                raise ValueError(f'Expected one {file}, found {paths}')
            shutil.copyfile(paths[0],src/file)
            digest = hashlib.sha256((src/file).read_bytes()).hexdigest()
            print(digest,' transfer/'+file,file=manifest)
            print(mod,flush=True)
            out = run(['lean','-j1','-DElab.async=false','-o',mod+'.olean',str(src/file)])
            print(out,end='',flush=True)
            if 'sorryAx' in out or 'declaration uses `sorry`' in out:
                raise ValueError(f'Incomplete proof in {file}')
            audit.extend(out.splitlines())
    for name in ['FusionModel.Sep.world','FusionModel.Sep.simple','FusionModel.nonhalt_iff',
                 'FusionModel.popwip_iff','FusionModel.named_test','FusionModel.valuation_iff',
                 'FusionModel.of_equality','FusionModel.factor','FusionModel.guarded_iff',
                 'FusionModel.remaining','FusionModel.shrink','FusionModel.has_valuation',
                 'FusionModel.consistency_valuation','FusionModel.runs_forever',
                 'FusionModel.halting_refutes','FusionModel.halts_iff_refutation',
                 'FusionModel.literal_iff','FusionModel.popwip_iff_refutation',
                 'FusionModel.small_model_iff','FusionModel.consistent',
                 'Internal.Language.test','Internal.Language.witnesses','Internal.Language.function',
                 *EXPECTED[case],'FusionModel.from_nonhalt','FusionModel.refutation_halts']:
        line = next((s for s in audit if s.startswith(f"'{name}' ")), '')
        deps = re.fullmatch(r"'.*' depends on axioms: \[([^\]]+)\]",line)
        if not deps or not set(deps[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}:
            raise ValueError(f'Missing or unexpected axiom report for {name}: {line}')
    print('Model theorem axiom audit passed.',flush=True)
    replay = run(['leanchecker','--verbose',*modules])
    if not set(modules) <= set(re.findall(r'^replaying (\w+)$',replay,re.M)):
        raise ValueError(f'Incomplete replay\n{replay}')
    print(replay,end='')
    print(f'Model replay passed for all {len(modules)} modules.',flush=True)

if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('case',choices=CASES)
    cli.add_argument('--out',type=Path,default=ROOT/'build')
    args = cli.parse_args()
    verify_model(args.case,ROOT.parent/'machines'/args.case,args.out.resolve()/args.case)
