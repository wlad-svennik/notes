"""Reconstruct the accelerated binary table from the previous release."""
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OLD = '05322e5fe68f9d76c7db730903b9fc697b7c7095563be4130dc537b3c0e11bd9'
NEW = '70fa59a811cf45846712f32e20d1b293b067f101850f9c5e0aeda5e23ebd6f47'
# Keys use the original labels. Distances are measured from the cell read.
EDITS = {
    (0, 1): (1, 'R', 22), (36, 1): (0, 'L', 23), (37, 1): (1, 'L', 92),
    (52, 1): (1, 'R', 38), (55, 1): (1, 'L', 58), (57, 1): (1, 'L', 92),
    (66, 0): (1, 'R', 49), (75, 0): (0, 'R', 0), (72, 0): (1, 'R', 53),
    (90, 0): (0, 'L', 125),
    (121, 0): (1, 'L', 15), (121, 1): (1, 'L', 125),
    (123, 1): (0, 'L', 125), (125, 1): (0, 'L', 9),
    (5, 1): (1, 'L', 2),  # OpenTuring shortcut
}

def rename(q):
    return {135:93, 136:135}.get(q, q)

def reconstruct():
    data = (ROOT/'reference136.tm').read_bytes()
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
