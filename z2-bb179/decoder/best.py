from optimize import *
from simpler import choices
def check(layout,mode,full=True):
    rows=choices(mode)
    assert mode in (0,1,2,3,4,5,6,7,10,12,20,22,30,32,50,52)
    db=[list(enumerate(r)) for key,r in rows]
    table,order=build(layout,db)
    tags=[tuple(map(int,i.split('.'))) for i in layout.split()[0].strip(',').split(',')]
    assert sorted(i for i,j in tags)==list(range(len(rows)))
    assert tags[-1]==(len(rows)-1,0)
    assert all(0<=j<len(db[i]) for i,j in tags)
    table.update(PATCH)
    encoded=encode(table)
    t,size,packed=read_table(encoded)
    assert table==t
    graph=compile_rows(order)
    digits,stats=closure(t,size,graph,masks(graph))
    if full:
        st=boot(t,size)
        print("sha256",hashlib.sha256(encoded).hexdigest())
        print("blank boot",st,"engine",engine(t),"data",data_cases(t,size))
        print("phases",stats)
    return encoded,size,order,[(rows[i][0],j) for i,j in tags]
if __name__=='__main__':
    pool=sorted((int(l.split()[2]),str(p),l) for p in Path().glob('*.tbl') for l in p.read_text().splitlines() if len(l.split())>10)
    for cost,p,l in pool:
        m=int(''.join(c for c in p if c.isdigit()))
        try: enc,n,order,keys=check(l,m)
        except (AssertionError,ValueError) as e: print('failed',cost,str(e)[:200]);continue
        print(p,cost,n,sum(map(len,order)),keys)
        Path('best.tm').write_bytes(enc)
        Path('best.word').write_text('\n'.join(order)+'\n')
        Path('best.layout').write_text(str(m)+'\n'+l+'\n')
        break
