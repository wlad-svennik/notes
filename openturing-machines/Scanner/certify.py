"""Produce the concrete OpenTuring results for the 4 x 14 scanner experiments."""
from verify_windows import names, BASE, reduced, inputs, run
import sys
sys.path.insert(0,str(BASE.parent))
from generate import pack

words=[int(x) for x in (BASE/'witness.txt').read_text().split()]
cand=[(i%2, 'R' if d==1 else 'L', q) for i,(q,d) in enumerate(reduced)]
out='module\n'+''.join(f'public import TenMachines.Tables.{name}\npublic meta import TenMachines.Tables.{name}\n' for name in names)
out+='''public import OpenTuring.Verification.PackedReplay

@[expose] public section
namespace TenMachines.Scanner
open OpenTuring.Machine.Packed OpenTuring.PartialRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def six : Machine ⟨8⟩ := Machine.ofLiteral ⟨8⟩ 6
  '''+str(pack(cand))+'''\n
'''
for i,x in enumerate(words,1):
    u=31+(x<<5)+(1<<57)
    out+=f'def test{i:02} (q : Nat) : Configuration := ⟨q,31,{x+(1<<52)}⟩\n'
    out+=f'def goal{i:02} (q : Nat) : Configuration := ⟨q,{int(f"{u:064b}"[::-1][:44],2)},{u>>44}⟩\n'
out+='\n'
for name in (*names, 'six'):
    small=name=='six'
    t=None if small else inputs(name)[0]
    for i,x in enumerate(words,1):
        k,q,l,r,j=run(x,t)
        target=f'goal{i:02} {q}' if j==39 else f'⟨{q},{l},{r}⟩'
        assert (j==39)==(not small or i<14)
        out+=f'''theorem {name}_{i:02} :
    advance (step {name if small else '('+name+'.original)'}) (test{i:02} {0 if small else 25}) {k} = some ({target}) := by
  replay_segment 128 balanced

'''
out+=f'''theorem six_misses : (⟨6,{l},{r}⟩ : Configuration) ≠ goal14 6 := by decide

end TenMachines.Scanner
'''
(BASE.parent/'TenMachines'/'Scanner.lean').write_text(out)
