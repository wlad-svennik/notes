from generate import BASE,CHECKPOINTS,read
from collections import deque

def data(name,tag,file):
    rows=read(BASE/file/(name+'.tm'))
    n=len(rows)//2
    table=',\n    '.join('⟨'+str(bool(a)).lower()+', .'+('right' if d=='R' else 'left')+', '+str(r)+'⟩' for a,d,r in rows)
    paths={0:[]}
    queue=deque([0])
    while queue:
        q=queue.popleft()
        if q==n: continue
        for bit in (0,1):
            r=rows[2*q+bit][2]
            if r not in paths:
                paths[r]=paths[q]+[bool(bit)]
                queue.append(r)
    assert set(paths)==set(range(n+1))
    ps=',\n    '.join(str(paths[q]).lower() for q in range(n+1))
    return f'''
def {tag}Table : Table :=
  ⟨#[
    {table}]⟩

theorem {tag}Agrees : Agrees {tag}Table {tag} := by
  exact ⟨rfl, by decide +kernel⟩

private def {tag}Paths : Array (List Bool) :=
  #[
    {ps}]

theorem {tag}Accessible (q : Nat) (hq : q ≤ {tag}Table.states) : Accessible {tag}Table q := by
  have p : ∀ i : Fin {n+1}, followWorking {tag}Table 0 ({tag}Paths[i.val]?.getD []) = some i.val := by
    decide +kernel
  have lt : q < {n+1} := Nat.lt_succ_of_le (show q ≤ {n} from hq)
  exact reachable_of_path {tag}Table 0 q _ .initial (p ⟨q,lt⟩)
'''
def main():
    root=BASE/'TenMachines'/'Classic'
    root.mkdir(exist_ok=True)
    for name in CHECKPOINTS:
        body=data(name,'original','data')+data(name,'revised','revised')
        (root/(name+'.lean')).write_text(f'''module
public import TenMachines.Proofs.{name}
public import TenMachines.Bridge

@[expose] public section
namespace TenMachines.{name}
open NFCS.Binary TenMachines.Bridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
{body}
theorem classic_iff :
    NFCS.Binary.Halts revisedTable ⟨0,0,0⟩ ↔ NFCS.Binary.Halts originalTable ⟨0,0,0⟩ :=
  (blank_equivalence revisedAgrees).trans
    (equivalent.trans (blank_equivalence originalAgrees).symm)

end TenMachines.{name}
''')
if __name__=='__main__':
    main()
