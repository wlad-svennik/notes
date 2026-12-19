from pathlib import Path
from best import check
import hashlib
from layout_trace import inspect

def replay(prefix='best'):
    assert hashlib.sha256(Path('machine.tm').read_bytes()).hexdigest() == 'e940213094bc0a60429cc3e965d118ac7a3dfc78afa2c1d3894c4de59af09584'
    mode, layout = Path(prefix+'.layout').read_text().splitlines()
    enc,n,order,keys=check(layout,int(mode))
    print("mode",mode,"working states",n,"rows",len(order),"symbols",sum(map(len,order)))
    assert enc==Path(prefix+'.tm').read_bytes()
    assert '\n'.join(order)+'\n'==Path(prefix+'.word').read_text()
    print("Exact table and row comparison passed.")
    inspect(prefix)
if __name__=='__main__':
    import sys
    replay(*sys.argv[1:])
