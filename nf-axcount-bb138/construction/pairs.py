"""Local matching bound for this fixed parse and the one-relay rule only.

A different parse, more flexible relays, or a changed program can beat it.
The check deliberately allows some relay cycles as a relaxation.
"""
from pathlib import Path
lines=Path(__file__).with_name('grammar.txt').read_text().splitlines()
n,k,root=map(int,lines[1].split())
nodes=[tuple(map(int,x.split())) for x in lines[3:3+n]]
def next_(i,b):return nodes[i][1+b] if i>=0 else -60 if i==-61 and b==0 else None
def can(i,j,b):
 a,c=next_(i,b),next_(j,b)
 return a==c or any(l!=i and r!=j and next_(l,b)==a and next_(r,b)==c for d,l,r in nodes)
edges=[(i,j) for i in range(n)for j in range(n) if nodes[i][0]==0 and nodes[j][0]==1 and can(i,j,0) and can(i,j,1)]
pairs=[tuple(map(int,x.split()))[:2] for x in lines[3+n:]]
left={i for i,j in edges}
assert len(edges)==14 and len(left)==13
assert len(pairs)==k==13 and all(p in edges for p in pairs)
assert len(set(i for p in pairs for i in p))==2*k
print("All 14 permissible pairs use one of these 13 left vertices:", sorted(left))
print("The listed pairs attain that bound. This decoder needs",n-k,"states under the tested rule.")
