"""Instantiate the Fusion Lean proofs. Generated data are certificate hints.

Every literal transition and every letter is checked using Lean's kernel. The
generator need not be trusted for their equality to the two input files.
"""
from pathlib import Path
import re
from coverage_templates import rows_data, adapt
from transfer import program
from controller import read_table, compile_rows, closure, masks, ENTRY, HALT, SLOTS, window

TEMPLATES = Path(__file__).resolve().parent / 'templates'


def balanced(items, combine, lo=0):
    if len(items) == 1:
        return str(items[0])
    split = len(items) // 2
    return combine(lo, lo + split, lo + len(items),
                   balanced(items[:split], combine, lo),
                   balanced(items[split:], combine, lo + split))


def table_data(table, n, packed):
    seen, order, edges = {0}, [0], []
    for q in order:
        if q == n:
            continue
        for i in (0,1):
            u = table[q,i][2]
            if u not in seen:
                seen.add(u)
                order.append(u)
                bit = str(bool(i)).lower()
                edges.append(f'private theorem reach{u} : Accessible compact {u} :=\n'
                             f'  Accessible.transition reach{q} (by decide) {bit}')
    assert len(seen) == n + 1
    ranges = [f'private theorem range{i} : ∀ q, q < {i+1} → Accessible compact q := '
              f'extendReach range{i-1} reach{i}' for i in range(1,n+1)]
    return dict(STATES=n, PACKED=packed, SPANNING='\n'.join(edges), RANGES='\n'.join(ranges))


def graph_data(table, n, rows, put):
    # Number arithmetic instructions consecutively. Keep the fixed footer
    # in the order used by the generic instruction lemmas.
    oldg = compile_rows(rows)
    g = program(rows)
    sup = masks(g)
    addr, _ = closure(table, n, g, sup, address=1622 if n==172 else 342)
    pcs = (sorted(p for p in oldg if p != HALT and p < 80000) + [89800] +
           sorted(p for p in oldg if p != HALT and 89000 <= p < 89800) + [85000] +
           sorted(p for p in oldg if p != HALT and p >= 800000) + [85002,85003,86000,HALT])
    # Preserve the layout used in the generic footer proof. Unreachable
    # slots in the proof's index array repeat a valid instruction.
    pcs[pcs.index(89047)] = 89045
    for p in (2,89048,86000):
        g[p],sup[p],addr[p]=g[89043],sup[89043],addr[89043]
    ix = {p:i for i,p in enumerate(pcs)}
    count = len(pcs)-1
    assert set(ix) == set(g) and count == len(addr) < 4096
    assert ix[ENTRY] == count - 45
    # Each node packs a sign, a three-bit slot, an eight-bit zero mask,
    # a concrete controller word and two twelve-bit successor indices.
    nodes = []
    for p in pcs[:-1]:
        op, reg, dest = g[p]
        z = sum(1<<i for i,r in enumerate(SLOTS) if r not in sup[p])
        fields = [int(op=='+'), SLOTS.index(reg), z, addr[p], ix[dest[0]],
                  ix[dest[1]] if len(dest) > 1 else 0]
        nodes.append(sum(x<<i for x,i in zip(fields,[0,1,4,12,68,80])))
    pages = [sum(x<<(j*92) for j,x in enumerate(nodes[k:k+32]))
             for k in range(0, count, 32)]
    literal = balanced(pages, lambda l,m,h,x,y: f'(if i < {m} then {x} else {y})')
    parts, imports = [], []
    for j, start in enumerate(range(0, count, 128)):
        name = f'Slice{j:02}'
        imports.append('import '+name)
        lines = ['import Range','namespace Wall','set_option maxRecDepth 20000',
                 'set_option maxHeartbeats 90000000']
        for i in range(start, min(count,start+128), 16):
            parts.append(f't{i}')
            lines.append(f'theorem t{i} : Span program {i} {min(16,count-i)} := span (by decide +kernel)')
        put(name, '\n'.join(lines+['end Wall']))
    def glue(l,m,h,a,b):
        s, i, k = 16*l, 16*m, min(16*h,count)
        return f'(glue (s:={s}) (m:={i-s}) (n:={k-i}) {a} {b})'
    put('Closed','\n'.join(imports+['namespace Wall','set_option maxRecDepth 30000',
          'theorem ready : Closed program := full '+balanced(parts, glue),
          '#print axioms ready', 'end Wall']))
    return dict(PAGES=literal, COUNT=count, ENTRY=ix[ENTRY])


def startup(table, put):
    # Use the register checkpoint common to these controllers. The bits
    # just left of the head and under the head have weight one in l and r.
    prefix = '1'*444 + '00' + ''.join('1'*(x+1)+'0' for x in [0,0,9,0,31,0,49])
    suffix = ''.join(map(str,window(1622 if len(table)==344 else 342)))+'001'
    target = (127,-10,int((prefix[::-1]+suffix[:39]),2),int(suffix[39:][::-1],2))
    def fmt(s):
        return '⟨'+','.join(map(str,s))+'⟩'
    def cat(parts):
        return balanced(parts,lambda l,m,h,x,y: f'(cat {x} {y})')
    q = h = l = r = 0
    imports, parts = [], []
    for j,b in enumerate(range(0, 1000000, 19200)):
        name = f'Trail{j:02}'
        imports.append('import '+name)
        start = fmt((q,h,l,r))
        lines = ['import Compose','namespace Boot','set_option maxRecDepth 100000',
                 'set_option maxHeartbeats 8000000',f'private def b{b} : Ray := {start}']
        cuts, prev, last = [], f'b{b}', b
        for k in range(b + 1, b + 19201):
            w,d,q = table[q,r%2]
            h += d
            if d == 1:
                l,r = l*2+w, r//2
            else:
                l,r = l//2, l%2+2*(w+2*(r//2))
            done = (q,h,l,r) == target
            if k % 150 == 0 or done:
                end = fmt((q,h,l,r))
                lines.extend([f'def r{k} : Ray := {end}',
                              f'theorem t{k} : Cut {k-last} {prev} r{k} := ⟨by decide +kernel⟩'])
                prev, last = f'r{k}', k
                cuts.append(f't{k}')
            if done:
                break
        lines.extend([f'theorem prefix{b} : Cut {k-b} {start} {end} :=','  '+cat(cuts),'end Boot'])
        parts.append(f'prefix{b}')
        put(name, '\n'.join(lines))
        if done:
            break
    assert done, 'failed to reach the register checkpoint'
    put('Startup', '\n'.join(imports+['namespace Boot','set_option maxRecDepth 30000',
        f'theorem entire : Cut {k} ⟨0,0,0,0⟩ {end} :=','  '+cat(parts),
        f'theorem startup : run {k} ⟨0,0,0,0⟩ = {end} := entire.result',
        '#print axioms startup', 'end Boot']))
    return dict(STEPS=k, LEFT=int(suffix[:39],2))


def generate(inputs, dest):
    dest.mkdir(exist_ok=False, parents=True)
    for file in ('word.txt','machine.tm'):
        (dest/file).write_bytes((inputs/file).read_bytes())
    rows = (dest/'word.txt').read_text().splitlines()
    table, n, packed = read_table((dest/'machine.tm').read_bytes())
    def put(module, t):
        (dest/(module+'.lean')).write_text(t.rstrip()+'\n')
    meta = dict(SIZE=10*len(rows)) | rows_data(rows) | table_data(table,n,packed) | graph_data(table,n,rows,put) | startup(table,put)
    def sub(m):
        key = m[1]
        return str(meta['COUNT']-int(key[2:]) if key.startswith('PC') else meta[key])
    for path in sorted(TEMPLATES.glob('*.lean')):
        body = re.sub('@@([A-Z0-9_]+)@@',sub,adapt(path.stem,path.read_text(),rows))
        assert '@@' not in body
        put(path.stem, body)
    return {k:v for k,v in meta.items() if k in ['SYMBOLS','STATES','STEPS','COUNT','ENTRY']}


if __name__ == '__main__':
    import sys
    print(generate(Path(sys.argv[1]),Path(sys.argv[2])))
