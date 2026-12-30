#!/usr/bin/env python3
"""Reconstruct the verified 134-state table and optionally repeat the search."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from assemble import DATA, assemble
import projection
import variants as generator
import verify

ROOT = Path(__file__).resolve().parent
SEEDS = json.loads((ROOT / "seeds.json").read_text("ascii"))


def digest(raw):
    return sha256(raw).hexdigest()


def inputs():
    initial = (ROOT / SEEDS["initial_layout"]).read_bytes()
    assert digest(initial) == "06a4d0efc63c43a682b7d0fd15410d8e7bc42873b4595059b7dcb01f6ef50bb7"
    variants = (ROOT / SEEDS["variants"]).read_bytes()
    assert generator.generate() == variants, "Variant order or content changed"
    assert digest(variants) == "5c3f595eb95882d3a8d9684dedf9336b27be7df41e794c97c02864c610515a4a"
    n, *families = variants.decode("ascii").splitlines()
    assert int(n) == len(families) == 7
    rows = []
    for family in families:
        count, *pairs = family.split()
        assert len(pairs) == 2 * int(count)
        assert set(pairs[1::2]) <= {"0", "1"}
        rows.append(pairs[::2])
    source = (DATA / "axcount.txt").read_bytes()
    assert digest(source) == "532988f28b0a9bdc62ac45560c57f70a9a625f6c90b7eba51531eb96baf1d996"
    before = source.decode("ascii").splitlines()
    assert [family[0] for family in rows] == before
    tree = initial.decode("ascii").split()[1]
    assert tree.replace("(", "").replace(")", "") == "".join(before)
    expected = [rows[i][j] for i, j in SEEDS["row_choices"]]
    assert expected == [before[0], "Z+Z*BC**A*C*BC*ZC*+*AC***", before[2],
                        before[3], before[4], before[1], before[6]]
    return expected


def predecessor():
    """Assemble the original 43-state decoder on the revised controller."""
    prior = (DATA / "axcount.txt").read_text("ascii").splitlines()
    _, tree, *edges = (ROOT / SEEDS["initial_layout"]).read_text("ascii").split()
    line = ",".join(prior) + ", " + " ".join([tree, *edges])
    raw, rows, stats = assemble(line)
    assert rows == prior and stats["states"] == 135 and stats["phases"] == 2676
    assert sum(map(len, rows)) == 127
    table, _, _ = verify.read_table(raw)
    # NFTransfer filled the vacated state 93 with the old final state.
    # The generic assembler uses these decoder slots in ascending order.
    slots = list(range(93, 111)) + list(range(130, 135))
    change = dict(zip(slots, slots[1:] + slots[:1]))

    def label(q):
        return change.get(q, q)

    raw = verify.pack({(label(q), b): (w, d, label(t))
                       for (q, b), (w, d, t) in table.items()})
    assert digest(raw) == "70fa59a811cf45846712f32e20d1b293b067f101850f9c5e0aeda5e23ebd6f47"
    print("Rebuilt the 135-state predecessor from the initial layout")
    return raw


def route(expected, reference):
    # The C++ step receives only the row tag and the parse tree.
    # It reconstructs all numeric fields independently of the record.
    tag = ",".join(expected) + ","
    tree = reference.split()[1]
    with TemporaryDirectory(prefix="route134-") as tmp:
        exe = Path(tmp) / "route"
        subprocess.run(["g++", "-O2", "-std=c++20", "route.cpp", "-o", str(exe)],
                       cwd=ROOT, check=True)
        candidate = subprocess.run([str(exe)], input=f"{tag} {tree}\n", text=True,
                                   stdout=subprocess.PIPE, check=True).stdout.strip()
    assert candidate == reference, "Rebuilt decoder differs from the reference"
    print("Rebuilt all 42 decoder states from the winning parse tree")
    return candidate


def full_search(reference):
    # The optimiser writes an evolving pool in its current directory.
    # Use a fresh directory so that the input package remains untouched.
    with TemporaryDirectory(prefix="ax134-") as tmp:
        work = Path(tmp)
        seed = SEEDS["initial_layout"]
        (work / seed).parent.mkdir(parents=True)
        for path in [seed, SEEDS["variants"]]:
            shutil.copyfile(ROOT / path, work / path)
        exe = work / "axs"
        print("Compiling the original C++ driver", flush=True)
        subprocess.run(["g++", "-O3", "-std=c++20", "-march=native", "axs.cpp",
                        "-o", str(exe)], cwd=ROOT, check=True)
        cmd = [str(exe), SEEDS["theory"], str(SEEDS["decoder_ceiling"]),
               str(SEEDS["random_seed"]), str(SEEDS["replay_evaluations"]), "1"]
        print("Starting the seeded search", flush=True)
        lines = subprocess.run(cmd, cwd=work, stdout=subprocess.PIPE,
                               check=True, text=True).stdout.splitlines()
        matches = [i for i, line in enumerate(lines, 1) if line == reference]
        if not matches:
            raise SystemExit("Search trajectory differed. Run without --search for the recorded layout.")
        print(f"Rediscovered the exact layout on output line {matches[0]}")
        return lines[matches[0] - 1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--route", action="store_true", help="rebuild the decoder from the parse tree")
    mode.add_argument("--search", action="store_true", help="compile and repeat the original seeded search")
    parser.add_argument("--reference", type=Path, metavar="DIR",
                        help="also compare to machine.tm and word.txt in DIR")
    parser.add_argument("--output", type=Path, metavar="DIR",
                        help="write the checked table, word and layout to a new directory")
    args = parser.parse_args()
    expected = inputs()
    old = predecessor()
    saved = (ROOT / SEEDS["winning_layout"]).read_bytes()
    assert digest(saved) == "671da8e9891ec872e166ce98b25cfe51a30766a0426d9360b56529147d464df5"
    layout = saved.decode("ascii").strip()
    if args.route:
        layout = route(expected, layout)
    if args.search:
        layout = full_search(layout)

    raw, rows, stats = assemble(layout)
    assert rows == expected
    assert sum(map(len, rows)) == 130
    assert (0, 1) in projection.closure(rows)
    assert (0, 1) not in projection.closure(rows, header=False)
    word = ("\n".join(rows) + "\n").encode("ascii")
    assert digest(raw) == SEEDS["expected_table_sha256"]
    assert digest(word) == SEEDS["expected_word_sha256"]
    table, n, _ = verify.read_table(raw)
    assert n == SEEDS["expected_states"] == 134
    assert stats["successors"] == {(72, 0): 0, (86, 0): 1, (96, 0): 0}
    assert stats["instructions"] == 1883 and stats["phases"] == 2769
    assert stats["longest_phase"] == 558 and stats["halt_routes"] == 1
    assert verify.startup_word(rows) == 70 and verify.boot(table, n) == 385830
    assert verify.data_cases(table, n) == dict(ordinary=768, install=600, invalid_borrow=1)
    print(f"Checked {n} working states, 130 letters and {stats['phases']} controller phases")
    print("machine.tm  " + digest(raw))
    print("word.txt    " + digest(word))
    if args.reference:
        for name, contents in (("machine.tm", raw), ("word.txt", word)):
            assert (args.reference / name).read_bytes() == contents, f"Mismatch in {name}"
        if (args.reference / "reference135.tm").is_file():
            assert (args.reference / "reference135.tm").read_bytes() == old
        print("Reference files match byte for byte")
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)
        (args.output / "reference135.tm").write_bytes(old)
        (args.output / "machine.tm").write_bytes(raw)
        (args.output / "word.txt").write_bytes(word)
        (args.output / "decoder.layout").write_bytes((layout + "\n").encode("ascii"))


if __name__ == "__main__":
    main()
