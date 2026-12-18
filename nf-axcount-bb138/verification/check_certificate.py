#!/usr/bin/env python3
"""Replay the exported declarations with the Lean kernel and/or the independent Nanoda checker.
Use the official Lean 4.35.0 distribution. This route needs no Mathlib installation.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile, sys

HERE = Path(__file__).resolve().parent
STANDARD = ['Classical.choice','Quot.sound','propext']
ROOTS = ['CountingMachine.checked_machine',
         'CountingMachine.blank_halts_iff_counting_refutes',
         'CountingMachine.blank_nonhalting_iff_consistent',
         'AxCount138.checked', 'AxCount138.consistency']
MACHINE = '424aea7979e6a7f486dce6462011095a13db30d083f1963823646a4a9f52e822'

def increase_stack():
    if os.name == 'posix':
        import resource
        soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
        cap=512*1024*1024
        if hard!=resource.RLIM_INFINITY: cap=min(cap,hard)
        if soft!=resource.RLIM_INFINITY and soft<cap:
            resource.setrlimit(resource.RLIMIT_STACK,(cap,hard))

def digest(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

def audit(path, roots):
    # Inspect declarations independently of the kernel and Nanoda. This step
    # checks names and the allowed axiom list, not the correctness of proofs.
    names={0:''}
    axs=[]
    found=set()
    meta=None
    with path.open('rb') as f:
        for line in f:
            if line.startswith(b'{"meta"'):
                meta=json.loads(line)['meta']
            elif line.startswith(b'{"in"'):
                row=json.loads(line)
                entry=row.get('str') or row['num']
                pre=names[entry['pre']]
                part=str(entry.get('str',entry.get('i')))
                names[row['in']]=pre+'.'+part if pre else part
            elif line.startswith(b'{"axiom"'):
                decl=json.loads(line)['axiom']
                axs.append(names[decl['name']])
            elif line.startswith(b'{"thm"'):
                name=names[json.loads(line)['thm']['name']]
                if name in roots:found.add(name)
    if not meta or meta['lean']['version']!='4.35.0':
        raise ValueError('Unexpected Lean export version')
    if set(roots)!=found:
        raise ValueError('Missing declarations '+str(set(roots)-found))
    if sorted(axs)!=STANDARD:
        raise ValueError('Unexpected axiom list '+str(axs))
    return dict(lean=meta['lean'],exporter=meta['exporter'],axioms=sorted(axs),theorems=sorted(found))

def replay(proof, roots, use):
    increase_stack()
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    if not re.search(r'version 4\.35\.0(?:,| )',version):raise SystemExit(version)
    print(version,flush=True)
    if use in ('kernel','both'):
        print('Checking the export in an empty Lean environment',flush=True)
        subprocess.run(['leanchecker','--from-export',str(proof)],check=True)
        print('Lean kernel replay passed.',flush=True)
    if use in ('nanoda','both'):
        print('Checking the export with Nanoda',flush=True)
        config=dict(export_file_path=str(proof),use_stdin=False,permitted_axioms=STANDARD,
            unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,
            num_threads=4,pp_declars=roots,unknown_pp_declar_hard_error=True,pp_to_stdout=True,print_success_message=True)
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/'nanoda.json'
            p.write_text(json.dumps(config))
            subprocess.run(['nanoda_bin',str(p)],check=True)
        print('Nanoda replay passed.',flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checker',choices=['both','kernel','nanoda'],default='both')
    parser.add_argument('--export',type=Path,help='check a fresh export of the same named roots instead')
    args=parser.parse_args()
    if digest(HERE.parent/'proof'/'machine.tm')!=MACHINE:
        raise SystemExit('Machine differs from the verified bytes.')
    path=(args.export or (HERE/'certificate.ndjson')).resolve()
    actual=digest(path)
    if not args.export and actual!=(HERE/'certificate.sha256').read_text().split()[0]:
        raise SystemExit('Export digest mismatch.')
    print('Machine SHA-256',MACHINE,flush=True)
    print('Export SHA-256',actual,flush=True)
    print(json.dumps(audit(path,ROOTS),indent=2),flush=True)
    replay(path,ROOTS,args.checker)

if __name__=='__main__':main()
