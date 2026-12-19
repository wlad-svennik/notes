"""Run the search on a word, then check and materialize the best physical result."""
from pathlib import Path
import hashlib,sys,subprocess
from assemble import *
PATCH={(67,0):(1,-1,10), (67,1):(0,-1,66), (66,1):(1,1,58)}
def evaluate(layout,rows,full=False):
    table,order=build(layout,[[(0,r),(1,r.translate(str.maketrans("AB","BA")))] for r in rows])
    tags=[tuple(map(int,i.split('.'))) for i in layout.split()[0].strip(',').split(',')]
    assert sorted(i for i,j in tags)==list(range(len(rows)))
    assert tags[-1]==(len(rows)-1,0)
    assert all(j in (0,1) for i,j in tags)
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
    return encoded,size,order

def main(word,prefix,secs='5',seed='123',fixed='2'):
    rows=Path(word).read_text().split()
    compile_rows(rows)
    assert len(''.join(rows))<1000 and rows[0][0]!='A'
    print(len(rows),"rows",len(''.join(rows)),"symbols")
    if float(secs)>0:
        if not Path('opt').exists():
            subprocess.run(['g++','-std=c++20','-O3','-march=native','opt.cpp','-o','opt'],check=True)
        with open(prefix+'.tbl','w') as out:
            subprocess.run(['./opt',secs,seed,fixed],input='\n'.join(rows),text=True,stdout=out,check=True)
    lines=Path(prefix+'.tbl').read_text().splitlines()
    assert lines,"No physically eligible decoder"
    for layout in sorted(lines,key=lambda s:int(s.split()[2])):
        try:
            encoded,size,order=evaluate(layout,rows,True)
        except (AssertionError,ValueError) as ex:
            print("failed",layout.split()[2],str(ex)[:200],file=sys.stderr)
            continue
        Path(prefix+'.tm').write_bytes(encoded)
        Path(prefix+'.word').write_text('\n'.join(order)+'\n')
        Path(prefix+'.layout').write_text(layout+'\n')
        print("Passed",size,"working states.")
        return
    raise ValueError("No candidate passed full controller replay")
if __name__=='__main__':
    main(*sys.argv[1:])
