"""Assemble the joint theorem and the declaration audit."""
from generate import BASE, CHECKPOINTS
names=list(CHECKPOINTS)
header='module\npublic import TenMachines.Timing\n'
header+=''.join(f'public import TenMachines.Classic.{k}\n' for k in names)
term='\n@[expose] public section\nnamespace TenMachines\n\n'
term+='theorem all_equivalent :\n    '+' ∧\n    '.join(f'(NFCS.Binary.Halts {k}.revisedTable ⟨0,0,0⟩ ↔ NFCS.Binary.Halts {k}.originalTable ⟨0,0,0⟩)' for k in names)+' :=\n  ⟨'+',\n   '.join(f'{k}.classic_iff' for k in names)+'⟩\n\n'
term+='theorem same_outputs (P : OpenTuring.Machine.Packed.Configuration → Prop) :\n    '
term+=' ∧\n    '.join(f'(OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step {k}.revised) OpenTuring.Machine.Packed.blank P ↔\n     OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step {k}.original) OpenTuring.Machine.Packed.blank P)' for k in names)+' :=\n  ⟨'+',\n   '.join(f'terminal_iff {k}.conditions P' for k in names)+'⟩\n\nend TenMachines\n'
(BASE/'TenMachines'/'All.lean').write_text(header+term)
a='import TenMachines\nopen TenMachines\n'
a+=''.join(f'#print axioms TenMachines.{k}\n' for k in ('all_equivalent','same_outputs','times','Bridge.equivalent','Bridge.sameRun'))
for k in names:
    a+=''.join(f'#print axioms TenMachines.{k}.{decl}\n' for decl in ('source','output','conditions','classic_iff','originalAccessible','revisedAccessible','original_checkpoint','revised_checkpoint','live'))

import csv
records=list(csv.DictReader((BASE/'results.csv').read_text().splitlines()))
for fn, subset in [('NF',records[:3]),('Other',records[3:])]:
    s='module\npublic import TenMachines.Saving\n'
    for rec in subset:
        k=rec['machine']
        s+=f'public import TenMachines.Classic.{k}\npublic import TenMachines.Runs.{k}\n'
    s+='\n@[expose] public section\nnamespace TenMachines\nopen OpenTuring.Machine.Packed OpenTuring.PartialRun\n'
    for rec in subset:
        k=rec['machine']
        s+=f'''
namespace {k}

theorem saving : Saves original revised {rec["revised_steps"]} {rec["saved"]} :=
  saves_after conditions original_checkpoint revised_checkpoint rfl
    (by simp [valid,checkpoint]) live

theorem classic_run :
    Bridge.embed (NFCS.Binary.run revisedTable {rec["revised_steps"]} ⟨0,0,0⟩) = checkpoint :=
  (Bridge.sameRun revisedAgrees ⟨0,0,0⟩ (Nat.zero_le _) _ _ revised_checkpoint).1
'''
        if k!='Z147':
            s+=f'''
set_option exponentiation.threshold 1024 in
theorem decoded : checkpoint = {"nfFrame" if fn=="NF" else "otherFrame"} := by rfl
'''
            a+=f'#print axioms TenMachines.{k}.decoded\n'
        s+=f'\nend {k}\n'
        for v in ['saving','classic_run','equivalent']:
            a+=f'#print axioms TenMachines.{k}.{v}\n'
    (BASE/'TenMachines'/(fn+'.lean')).write_text(s+'\nend TenMachines\n')
for k in names[:3]+['six']:
    for j in range(1,15):
        a+=f'#print axioms TenMachines.Scanner.{k}_{j:02}\n'
a+='#print axioms TenMachines.Scanner.six_misses\n#print axioms TenMachines.saves_after\n'
(BASE/'TenMachines.lean').write_text('module\npublic import TenMachines.All\npublic import TenMachines.NF\npublic import TenMachines.Other\npublic import TenMachines.Scanner\n')
(BASE/'Audit.lean').write_text(a)
