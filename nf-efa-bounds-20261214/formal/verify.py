#!/usr/bin/env python3
"""Build the formal supplement from the pinned release sources; replay every kernel target."""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time, zipfile
ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
RELEASES = {
 'nf130': ('nf-bb130/Pure_NF_130.zip', 'Pure_NF_130', '3c6cbbe5f55b3f7faf7d7e50191357b029080ef1416c962bfa258e5ffe277138'),
 'axcount141': ('nf-axcount-bb141/NF_AxCount_141.zip', 'NF_AxCount_141', None),
 'cs149': ('nf-cs-bb149/NFCS149.zip', 'NFCS149', None),
}
COMMON = ['FiniteSplitCertificate','ExtensionAlgebra','FiniteTapeBounds','NumericalProofTransform',
          'InstructionBounds','CommandCertificateBounds','PortCertificateBounds','PhysicalCertificateBounds','ReleaseCertificates','FieldBounds','CertificateSerialization','RadixEncoding','NaturalCertificateBounds']
PURE = ['Recoding','Certificates','Bounds','Examples','NF132Original','SourceBinding','NF130CommandCertificate']
P = argparse.ArgumentParser(description=__doc__)
P.add_argument('--out',type=Path,required=True,help='Fresh output directory')
P.add_argument('--release',choices=['all',*RELEASES],default='all')
P.add_argument('--lean-bin',type=Path)
P.add_argument('--jobs',type=int,default=2)
P.add_argument('--full-endpoints',action='store_true',help='Also rebuild original theory calibrations; fetches pinned Mathlib dependencies')
a=P.parse_args()
if a.jobs<1: P.error('--jobs must be positive')
OUT=a.out.resolve(); OUT.mkdir(parents=True,exist_ok=False)
env=os.environ.copy()
if a.lean_bin: env['PATH']=str(a.lean_bin.resolve())+os.pathsep+env.get('PATH','')
env.pop('LEAN_PATH',None)
lean=shutil.which('lean',path=env['PATH']); checker=shutil.which('leanchecker',path=env['PATH'])
if not lean or not checker: P.error('Lean and leanchecker must both be available')
version=subprocess.check_output([lean,'--version'],env=env,text=True).strip()
if not re.search(r'version 4\.35\.0(?:,| )',version): P.error('Expected Lean 4.35.0')
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def run(cmd,cwd,environment,log):
    with log.open('w') as f:
        rc=subprocess.run(cmd,cwd=cwd,env=environment,stdout=f,stderr=subprocess.STDOUT).returncode
    output=log.read_text()
    if rc or 'sorryAx' in output or 'declaration uses `sorry`' in output:
        raise SystemExit('Verification failed: '+str(log)+'\n'+output[-6000:])
    return output
manifest=json.loads((ROOT/'sources.json').read_text())
for name,sha in manifest['formal_sources'].items():
    if digest(ROOT/name)!=sha: raise SystemExit('Formal source digest mismatch: '+name)
    if name.endswith('.lean') and re.search(r'^\s*(?:private\s+)?axiom\s+', (ROOT/name).read_text(), re.M):
        raise SystemExit('New axiom declaration in formal source: '+name)
original=(ROOT/'upstream/NF132_Gate42.lean').read_text()
expected=original.replace('namespace Gate42','namespace NF132Original').replace('end Gate42','end NF132Original')
if (ROOT/'lean/NF132Original.lean').read_text().split('-/\n',1)[1]!=expected:
    raise SystemExit('NF132 source binding differs from the pinned namespace-renamed source')
receipt={'lean':version,'scope':'Formal components of the numerical transfer; see README for the exact endpoints',
         'formal_sources':manifest['formal_sources'],'releases':{}}
for label in ([a.release] if a.release!='all' else RELEASES):
    archive_name,folder,_=RELEASES[label]
    archive=REPO/archive_name
    expected_hash=manifest['archives'][label]['sha256']
    if digest(archive)!=expected_hash: raise SystemExit('Archive digest mismatch: '+archive_name)
    work=OUT/label; work.mkdir()
    with zipfile.ZipFile(archive) as z: z.extractall(work/'release')
    release=work/'release'/folder
    for line in (release/'SHA256SUMS').read_text().splitlines():
        sha,name=line.split('  ',1)
        if digest(release/name)!=sha: raise SystemExit('Release source digest mismatch: '+name)
    with zipfile.ZipFile(release/'NF_CS_Full_Lean.zip') as z: z.extractall(work/'context')
    base=work/'context/NF_CS_Full_Lean'
    src=base/'lean'; build=base/'build'
    for f in (release/'proof').iterdir():
        if f.suffix not in ('.lean','.tm'): continue
        target=src/f.name
        if target.exists() and target.read_bytes()!=f.read_bytes(): raise SystemExit('Conflicting archived module: '+f.name)
        shutil.copyfile(f,target)
    targets=COMMON+(PURE if label=='nf130' else [])
    for name in targets: shutil.copyfile(ROOT/'lean'/(name+'.lean'),src/(name+'.lean'))
    (src/'FormalSupplement.lean').write_text('\n'.join('import '+x for x in ['Numerical',*targets])+'\n')
    print(label+': building original numerical proof and formal supplement',flush=True)
    started=time.monotonic()
    run([sys.executable,str(base/'replay.py'),'FormalSupplement','--jobs',str(a.jobs)],base,env,work/'build.log')
    local_env=dict(env,LEAN_PATH=str(build))
    results=[]
    for name in ['Numerical',*targets]:
        log=work/(name+'.kernel.log')
        run([checker,name],src,local_env,log)
        compilation=(build/(name+'.log')).read_text()
        (work/(name+'.axioms.log')).write_text(compilation)
        audits=[line for line in compilation.splitlines() if 'axioms' in line]
        for line in audits:
            if 'depends on axioms:' in line:
                deps=line.split('[',1)[1].split(']',1)[0]
                unexpected=set(x.strip() for x in deps.split(','))-{'propext','Classical.choice','Quot.sound',''}
                if unexpected: raise SystemExit('Unexpected axioms in '+name+': '+str(unexpected))
        results.append({'module':name,'compiled':True,'leanchecker':True,'axiom_audit':audits})
    full_checked=False
    if a.full_endpoints:
        lake=shutil.which('lake',path=env['PATH'])
        if not lake: raise SystemExit('lake is required for --full-endpoints')
        lake_dir=base/'deps/nf-interp/standalone'
        run([lake,'exe','cache','get',*(base/'mathlib-targets.txt').read_text().splitlines()],lake_dir,env,work/'mathlib-cache.log')
        run([lake,'env',sys.executable,str(base/'replay.py'),'EndToEnd','--jobs',str(a.jobs)],lake_dir,env,work/'EndToEnd.log')
        full_checked=True
    receipt['releases'][label]={'archive_sha256':digest(archive),'machine_sha256':digest(release/'proof/machine.tm'),
        'seconds':round(time.monotonic()-started,2),'modules':results,'full_original_endpoint':full_checked}
    (OUT/'verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(label+': all compiler and kernel checks passed',flush=True)
print('Verified '+str(len(receipt['releases']))+' releases; receipt: '+str(OUT/'verification.json'))
