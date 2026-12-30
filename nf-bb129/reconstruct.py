"""Reconstruct the accelerated binary table from the previous release."""
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OLD = 'e940213094bc0a60429cc3e965d118ac7a3dfc78afa2c1d3894c4de59af09584'
NEW = '5d1560893ee375031fc28e2aa801555e3218ab1c8bc78f73a71825e8b231f983'
# Keys use the original labels. Distances are measured from the cell read.
EDITS = {
    (0, 1): (1, 'R', 22), (36, 1): (0, 'L', 23), (37, 1): (1, 'L', 92),
    (52, 1): (1, 'R', 38), (55, 1): (1, 'L', 58), (57, 1): (1, 'L', 92),
    (66, 0): (1, 'R', 49), (75, 0): (0, 'R', 0), (80, 0): (1, 'R', 53),
    (97, 0): (0, 'L', 125),
    (121, 0): (1, 'L', 15), (121, 1): (1, 'L', 125),
    (123, 1): (0, 'L', 125), (125, 1): (0, 'L', 9),
    (5, 1): (1, 'L', 2),  # OpenTuring shortcut
}

def rename(q):
    return {129:93, 130:129}.get(q, q)

def reconstruct():
    data = (ROOT/'reference130.tm').read_bytes()
    if sha256(data).hexdigest() != OLD:
        raise ValueError("Wrong reference file")
    new = {}
    for line in data.decode('ascii').splitlines():
        q, b, w, d, p = line.split()
        key = (int(q), int(b))
        w, d, p = EDITS.get(key, (int(w), d, int(p)))
        if int(q) != 93:
            if p == 93:
                raise ValueError("Edge to deleted state")
            new[rename(int(q)),int(b)] = (w,d,rename(p))
    return ''.join(f'{q} {b} {w} {d} {p}\n' for (q,b),(w,d,p) in sorted(new.items())).encode('ascii')

if __name__ == '__main__':
    data = reconstruct()
    if sha256(data).hexdigest() != NEW:
        raise ValueError("Reconstruction failed")
    for path in ['machine.tm', 'proof/machine.tm']:
        if data != (ROOT/path).read_bytes():
            raise ValueError("Mismatched file "+path)
    print(NEW, ' machine.tm')
