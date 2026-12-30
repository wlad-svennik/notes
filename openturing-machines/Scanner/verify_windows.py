"""Check the witness against the three original arithmetic programs."""
from pathlib import Path
import walk

BASE=Path(__file__).resolve().parent
names=('NF130','AxCount136','CS143')
states={25,28,29,30,31,45,65}
reduced=[(1,1),(0,1),(2,1),(0,1),(3,1),(3,-1),(4,-1),(1,1),(0,1),(5,-1),(5,-1),(6,-1)]
def inputs(name):
    t,n,_=walk.read_table((BASE.parent/'data'/(name+'.tm')).read_bytes())
    g=walk.compile_rows((BASE/(name+'.txt')).read_text().split())
    m=walk.masks(g)
    ds,_=walk.closure(t,n,g,m)
    xs={2*x+1 for pc,x in ds.items() if any(ret==25 for ret,_,_ in walk.outgoing(g[pc],m[pc]))}
    for x in xs:
        assert x>>39==9891%2048 and x<2**50 and x>0
    return t,xs

def run(x,table):
    small=table is None
    l,r=31,x+(1<<52)
    q,j=(0 if small else 25),0
    seen=set()
    while q!=(6 if small else 127):
        if (q,j) in seen:return None
        seen.add((q,j))
        b=r&1
        if small:
            target,d=reduced[2*q+b]
        else:
            assert q in states
            w,d,target=table[q,b]
            assert w==b
        if d==1:l=2*l+b;r>>=1
        else:r=2*r+(l&1);l>>=1
        j+=d;q=target
        assert -5<=j<=58
    return len(seen),q,l,r,j

def main():
    data=[inputs(k) for k in names]
    shared=set.intersection(*(xs for t,xs in data))
    assert len(shared)==135
    words=[int(z) for z in (BASE/'witness.txt').read_text().splitlines()]
    assert len(words)==len(set(words))==14 and set(words)<=shared
    for t,xs in data:
        assert all(run(x,t)[4]==39 for x in xs)
    counter=0
    for x in words:
        a=run(x,data[0][0])
        assert all(run(x,t)==a for t,_ in data)
        b=run(x,None)
        if b and b[4]==39:
            assert a[2:]==b[2:]
            counter+=1
    assert counter==13 and all(run(x,None)[4]==39 for x in words[:13])
    print('135 common windows. Seven states pass all 14 witnesses. The specified six-state table passes the first 13.')
    print('Last six-state run ends at',run(words[-1],None))
if __name__=='__main__':main()
