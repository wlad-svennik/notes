"""Generate the packed OpenTuring instances and their replay statements from literal files."""
from pathlib import Path
import csv
BASE = Path(__file__).resolve().parent
CHECKPOINTS = dict(NF130=432108, AxCount136=430128, CS143=431118, PA140=432506,
    Z2_139=432506, Z2_141=438470, ZF143=436482, ZF145=436482, Z147=12379, Z150=433500)

def read(path):
    rows=[]
    for i,line in enumerate(path.read_text().splitlines()):
        q,b,a,d,r=line.split()
        assert (int(q),int(b))==divmod(i,2)
        assert a in ('0','1') and d in ('R','L')
        rows.append((int(a),d,int(r)))
    n=len(rows)//2
    assert len(rows)==2*n and n<256
    assert [(i,r) for i,(_,_,r) in enumerate(rows) if r>=n]==[(88,n)]
    return rows

def simulate(rows,steps):
    q=l=r=h=uses=0
    for _ in range(steps):
        a,d,t=rows[2*q+(r&1)]
        uses += q==5 and (r&1)
        if d=='R':
            l=2*l+a
            r>>=1
            h+=1
        else:
            r=(r>>1)*4+2*a+(l&1)
            l>>=1
            h-=1
        q=t
    return (q,l,r,h),uses

def pack(rows):
    return sum((4*t+2*a+(d=='R')) << (10*i) for i,(a,d,t) in enumerate(rows))

def render(rows):
    return ''.join(f'{i//2} {i%2} {a} {d} {t}\n' for i,(a,d,t) in enumerate(rows))

def main():
    out=BASE/'TenMachines'
    for subdir in ('Tables','Runs','Proofs'):
        (out/subdir).mkdir(exist_ok=True, parents=True)
    (BASE/'revised').mkdir(exist_ok=True)
    report=[]
    for name,steps in CHECKPOINTS.items():
        path=BASE/'data'/f'{name}.tm'
        orig=read(path)
        assert path.read_bytes()==render(orig).encode()
        n=len(orig)//2
        fast=orig.copy()
        assert fast[11]==(1,'L',5)
        fast[11]=(1,'L',2)
        (BASE/'revised'/path.name).write_bytes(render(fast).encode())
        end,k=simulate(orig,steps)
        after=steps-2*k
        assert simulate(fast,after)==(end,k)
        q,l,r,h=end
        assert (q,h)==((25,-49) if name=='Z147' else (127,-10))
        report.append([name,n,steps,after,steps-after,k,q,h,l,r])
        (out/'Tables'/f'{name}.lean').write_text(f'''module
public import OpenTuring.Machine.Packed

@[expose] public section
namespace TenMachines.{name}
open OpenTuring.Machine.Packed

def original : Machine ⟨8⟩ := Machine.ofLiteral ⟨8⟩ {n}
  {pack(orig)}

def revised : Machine ⟨8⟩ := Machine.ofLiteral ⟨8⟩ {n}
  {pack(fast)}

def checkpoint : Configuration := ⟨{q},
  {l},
  {r}⟩

end TenMachines.{name}
''')
        (out/'Runs'/f'{name}.lean').write_text(f'''module
public import TenMachines.Tables.{name}
public meta import TenMachines.Tables.{name}
public import OpenTuring.Verification.PackedReplay

@[expose] public section
namespace TenMachines.{name}
open OpenTuring.Machine.Packed OpenTuring.PartialRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem original_checkpoint :
    advance (step original) blank {steps} = some checkpoint := by
  replay_segment 128 balanced

theorem revised_checkpoint :
    advance (step revised) blank {after} = some checkpoint := by
  replay_segment 128 balanced

theorem live : checkpoint.state < revised.workingStates := by decide

end TenMachines.{name}
''')
    with (BASE/'results.csv').open('w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('machine states original_steps revised_steps saved shortcut_uses state physical_head left_bits right_bits'.split())
        w.writerows(report)
if __name__=='__main__':
    main()
