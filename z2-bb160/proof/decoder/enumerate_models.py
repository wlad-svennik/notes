from bound import *
from collections import Counter
def solver(word, budget, assignments=None, verbose=True, callback=None):
    incoming=vertices(word)
    left=[q for q in incoming if incoming[q]=={1}]
    right=[q for q in incoming if incoming[q]=={0}]
    def relays(i,j,k):
        return [r for r in incoming if r[0]!=i and r[1]!=j and child(r[0],k)==i[k] and child(r[1],k)==j[k]]
    opts={(i,j):[None if i[k]==j[k] else relays(i,j,k) for k in range(2)] for i in left for j in right}
    edges={p:r for p,r in opts.items() if [] not in r}
    adj={x:[y for y in right if (x,y) in edges] for x in left}
    need=len(incoming)-budget
    def bound(state):
        match={}
        def augment(x,seen):
            for y in adj[x]:
                if y in seen or y in state:continue
                seen.add(y)
                if y not in match or augment(match[y],seen):
                    match[y]=x
                    return True
            return False
        for x in left:
            if x not in state:augment(x,set())
        return match
    def satisfied(aliases):
        done={(x,k) for x in incoming for k in range(2) if x not in aliases or aliases[x][k]==x[k]}
        def ready(node,k):
            return node not in aliases or (node,k) in done
        while True:
            more=0
            for x in left:
                if x not in aliases:continue
                y=aliases[x]
                for k,rs in enumerate(edges[x,y]):
                    if (x,k) in done:continue
                    if any(ready(r,0) and ready(r,1) and ready(r[0],k) and ready(r[1],k) for r in rs):
                        done.update(((x,k),(y,k)))
                        more+=1
            if not more:break
        return len(done)==2*len(incoming)
    if assignments is not None:
        by_text={show(x):x for x in incoming}
        paired=[tuple(by_text[x] for x in q) for q in assignments.values() if len(q)==2]
        aliases={i:j for x,y in paired for i,j in ((x,y),(y,x))}
        assert all((x,y) in edges or (y,x) in edges for x,y in paired)
        assert satisfied(aliases), "Submitted sharing fails the dependency test"
        assert len(paired)>=need

    visited,bad,good=0,0,0
    def solve(state,n):
        nonlocal visited,bad,good
        visited+=1
        if n>need:
            aliases={x:y for x,y in state.items() if y is not None}
            if satisfied(aliases):
                good+=1
                if callback is not None: callback(aliases,incoming,edges)
                if verbose and good==1:
                    print('Extra match',[(show(x), show(y)) for x,y in aliases.items() if x in left])
            else: bad+=1
            return
        m=bound(state)
        if n+len(m)<=need:return
        _,x=min((len([y for y in adj[x] if y not in state]),idx) for idx,x in enumerate(left) if x not in state and any(y not in state for y in adj[x]))
        x=left[x]
        for y in adj[x]:
            if y in state:continue
            state[x]=y;state[y]=x
            solve(state,n+1)
            del state[x],state[y]
        state[x]=None
        solve(state,n)
        del state[x]
    solve({},0)
    print('Explored',visited,'partial,',bad,'blocked and',good,'potentially better.')
    return good
if __name__=='__main__':
    import sys
    for file in sys.argv[1:]:
        t=Path(file).read_text().splitlines()[-1].split()
        solver(t[1],int(t[2])-(int(t[6])<0))
