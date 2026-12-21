from pathlib import Path

def read(folder,n,expected):
    f=Path(__file__).resolve().parent / folder
    rows=(f/'word.txt').read_text().splitlines()
    assert len(rows)==8 and sum(map(len,rows))==expected
    tab={}
    for line in (f/'machine.tm').read_text().splitlines():
        s,b,w,m,d=line.split()
        q,bit,v,r=map(int,(s,b,w,d))
        assert 0<=q<n and 0<=bit<=1 and 0<=v<=1 and m in ('L','R') and 0<=r<=n
        assert (q,bit) not in tab
        tab[q,bit]=(v,m,r)
    assert len(tab)==2*n and [i for i,t in tab.items() if t[2]==n]==[(44,0)]
    seen={0}
    while True:
        nxt=seen|{tab[q,b][2] for q in seen if q<n for b in (0,1)}
        if nxt==seen:break
        seen=nxt
    assert seen==set(range(n+1))
    print(folder, n,'working states,',len(tab),'transitions,',expected,'symbols')
    return rows,tab

p,P=read('../pa-bb144/verification',144,133)
z,Z=read('verification',145,139)
assert [i for i,(x,y) in enumerate(zip(p,z),1) if x!=y]==[6]
assert p[5]=='CAZ*+*+Z*CCA*+Z*A**+Z**'
assert z[5]=='CA*+BZ*+*+Z*CABZ*+*+Z*B**+Z**'
fixed=set(range(130))-(set(range(70,111))-{75,76,92,93})
assert len(fixed)==93
for q in fixed:
    for b in (0,1):
        def norm(t,n):
            v,d,r=t
            return v,d,('halt' if r==n else r if r in fixed else 'decoder')
        assert norm(P[q,b],144)==norm(Z[q,b],145)
print('Only row 6 differs. All 93 fixed states agree up to decoder and halt destinations.')
