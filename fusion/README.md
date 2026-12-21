# Fusion machines for PA, Z₂ and ZF

R. Gutin · 21 December 2026

Each binary Turing machine halts on an initially blank tape exactly when
its theory is inconsistent. All three use the same register interpreter
and proof search. The theory enters through an eight-row program compiled
into the decoder.

| Machine | Working states | Postfix program | Decoder including reset | Earlier version |
| --- | ---: | ---: | ---: | ---: |
| [Peano arithmetic](machines/PA140/) | [140](machines/PA140/machine.tm) | [133 symbols](machines/PA140/word.txt) | 46 | [144](https://github.com/wlad-svennik/notes/tree/main/pa-bb144) |
| [Second-order arithmetic](machines/Z2_141/) | [141](machines/Z2_141/machine.tm) | [139 symbols](machines/Z2_141/word.txt) | 47 | [145](https://github.com/wlad-svennik/notes/tree/main/z2-bb145) |
| [Zermelo–Fraenkel set theory](machines/ZF147/) | [147](machines/ZF147/machine.tm) | [152 symbols](machines/ZF147/word.txt) | 53 | [148](https://github.com/wlad-svennik/notes/tree/main/zf-bb148) |

[Joint paper](paper/Fusion_Three_Theories.pdf) · [LaTeX source](paper/Fusion_Three_Theories.tex) · [Lean proof guide](proof/) · [Download all three machines and proofs](https://github.com/wlad-svennik/notes/raw/refs/heads/main/fusion/Fusion_140_141_147.zip)

## One interpreter, three programs

In each machine directory, `machine.tm` lists current state, symbol read,
symbol written, direction and next state. Start in state 0 at cell 0 on
an all-zero two-way infinite tape. The only halt edge is `44 0 0 L n`, where
`n` is the number of working states. The counts are upper bounds.

The [assembler](engine/assemble.py) retains 93 states from a common template
and adds one comparison state plus the decoder. Each `word.txt` is the
complete numerical program. The [unary register engine](engine/Unary.md)
and [enumeration argument](engine/Bridge.md) explain how the machine looks
for a derivation of 2 by detachment. The three programs differ in the
operations their storage equations make available.

- **PA** uses finite dictionaries to represent sets by labelled ranges.
- **Z₂** reads a table twice to construct an invariant class. The proof
  uses two-sorted first-order semantics and full comprehension with parameters.
- **ZF** bounds both a class and codes for its subsets. The graph
  interpretation can omit Regularity because its internal cumulative
  hierarchy satisfies ZF. The 146-state shortcut analysed in section ZF 7
  fails by diagonalisation before Regularity enters the argument.

## Verification

From this directory, with Python 3.10 or later and assertions enabled, run

```sh
sha256sum -c SHA256SUMS
sh verify.sh
```

To check just one table, run `sh verify.sh PA140`, `sh verify.sh Z2_141`
or `sh verify.sh ZF147`. Each check reconstructs the program from the
formulas and wiring, compares the words with the paper and the transition
table byte for byte, and checks the controller with a second implementation.
It also tests seven deliberately corrupted inputs. The expected outputs are
[PA](machines/PA140/checks.log), [Z₂](machines/Z2_141/checks.log) and [ZF](machines/ZF147/checks.log).

For a clean formal build with Lean 4.35.0 and `leanchecker` on the path, run

```sh
cd proof
python3 -B build.py
```

The proof generator reads the same `machine.tm` and `word.txt` as the
finite checker. Lean verifies that each literal machine halts on the blank
tape if and only if its numerical program derives 2. It checks the first
point quotient, the storage equations and further lemmas with explicit
hypotheses. The full consistency equivalences rely on the mathematical
arguments in the paper.

[PA replay](proof/logs/PA140.log) · [Z₂ replay](proof/logs/Z2_141.log) · [ZF replay](proof/logs/ZF147.log)

## Decoder search

With a GNU C++20 compiler, run `sh search/reproduce.sh` from a machine's
directory. This uses the shared [search code](search/) and the selected
tree or seed for that machine. PA and Z₂ also include longer
`sh search/rediscover.sh` runs. Search trajectories may vary by compiler.
Verification uses only the selected program and layout.
