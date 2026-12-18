"""Render the raw two-symbol table as an explicit Lean array, without a macro."""
from pathlib import Path
import sys, hashlib
src=Path(sys.argv[1])
raw=src.read_bytes()
sha=hashlib.sha256(raw).hexdigest()
if sha!='424aea7979e6a7f486dce6462011095a13db30d083f1963823646a4a9f52e822':
    raise SystemExit('Wrong machine bytes.')
rows=[]
for i,line in enumerate(raw.decode('ascii').splitlines()):
    q,b,w,d,n=line.split()
    if (int(q),int(b))!=divmod(i,2) or not 0<=int(n)<=138: raise SystemExit('Unexpected transition.')
    instr='⟨'+{'0':'false', '1':'true'}[w]+', '+{'L':'.left','R':'.right'}[d]+', '+n+'⟩'
    rows.append(instr)
if len(rows)!=276: raise SystemExit('Wrong table length.')
print('''import Numerical

/- An explicit copy of the table in state order. Each line gives the two
   instructions for one state, with the zero entry first.
   SHA-256 '''+sha+''' -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
namespace AxCount138
open NFCS.Binary

def literal : Table := ⟨#[''')
for i in range(138):
    print('    '+rows[2*i]+', '+rows[2*i+1]+(',' if i<137 else '')+'  -- '+str(i))
print('''  ]⟩

theorem identical : literal = compact := rfl

theorem numerical :
    literal.states = 138 ∧ validRows literal = true ∧ haltEdges literal = 1 ∧
    (∀ q, q ≤ literal.states → Accessible literal q) ∧
    (Halts literal ⟨0,0,0⟩ ↔ Gate42.Generated 2) := by
  rw [identical]
  exact CountingMachine.table_checked

#print axioms identical
#print axioms numerical
end AxCount138''')
