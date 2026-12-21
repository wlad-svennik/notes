# Fusion machines for PA, Z₂ and ZF

R. Gutin · 21 December 2026

Lean 4.35.0 proves that each literal machine halts on a blank tape exactly
when its theory has a finite refutation. It also proves nonhalting directly
by constructing a model of each eight-row program in Lean's foundations.
All three machines use the same register interpreter and proof search.
The only inference rule is POPWIP (Pop Off a Premise When It’s Proven). The theory enters through an eight-row program compiled
into the decoder.

| Machine | Working states | Postfix program | Decoder including reset | Earlier version |
| --- | ---: | ---: | ---: | ---: |
| [Peano arithmetic](machines/PA140/) | [140](machines/PA140/machine.tm) | [133 symbols](machines/PA140/word.txt) | 46 | [144](https://github.com/wlad-svennik/notes/tree/main/pa-bb144) |
| [Second-order arithmetic](machines/Z2_141/) | [141](machines/Z2_141/machine.tm) | [139 symbols](machines/Z2_141/word.txt) | 47 | [145](https://github.com/wlad-svennik/notes/tree/main/z2-bb145) |
| [Zermelo–Fraenkel set theory](machines/ZF145/) | [145](machines/ZF145/machine.tm) | [165 symbols](machines/ZF145/word.txt) | 51 | [147](https://github.com/wlad-svennik/notes/tree/5533d475d9c258d52d3a1696c6253b437b61777e/fusion/machines/ZF147) |

[Joint paper](paper/Fusion_Three_Theories.pdf) · [LaTeX source](paper/Fusion_Three_Theories.tex) · [Lean proof guide](proof/) · [Sequent theorem](proof/POPWIP.lean) · [Original machine archive](https://github.com/wlad-svennik/notes/raw/refs/heads/main/fusion/Fusion_140_141_145.zip)

## One interpreter, three programs

In each machine directory, `machine.tm` lists current state, symbol read,
symbol written, direction and next state. Start in state 0 at cell 0 on
an all-zero two-way infinite tape. The only halt edge is `44 0 0 L n`, where
`n` is the number of working states. The counts are upper bounds.

The [assembler](engine/assemble.py) retains 93 states from a common template
and adds one comparison state plus the decoder. Each `word.txt` is the
complete numerical program. The [unary register engine](engine/Unary.md)
and [enumeration argument](engine/Bridge.md) explain how the machine looks
for a POPWIP proof of $\vdash 0\sim1$, whose numerical code is 2. The three programs differ in the
operations their storage equations make available.

- **PA** uses finite dictionaries to represent sets by labelled ranges.
- **Z₂** reads a table twice to construct an invariant class. The proof
  uses two-sorted first-order semantics and full comprehension with parameters.
- **ZF** bounds both a class and codes for its subsets. The graph
  interpretation can omit Regularity because its internal cumulative
  hierarchy satisfies ZF. The two successive readings keep the codes separate from the domain on which their values are specified. Section ZF 9 explains why a shorter proposed sequent fails.

## Verification

From this directory, with Python 3.10 or later and assertions enabled, run

```sh
sha256sum -c SHA256SUMS
sh verify.sh
```

To check just one table, run `sh verify.sh PA140`, `sh verify.sh Z2_141`
or `sh verify.sh ZF145`. Each check reconstructs the program from the
formulas and wiring, compares the words with the paper and the transition
table byte for byte, and checks the controller with a second implementation.
It also tests seven deliberately corrupted inputs. The expected outputs are
[PA](machines/PA140/checks.log), [Z₂](machines/Z2_141/checks.log) and [ZF](machines/ZF145/checks.log).

For a clean formal build with Lean 4.35.0 and `leanchecker` on the path, run

```sh
cd proof
python3 -B build.py
```

The proof generator reads the same `machine.tm` and `word.txt` as the
finite checker. Lean verifies that each literal machine halts on the blank
tape if and only if the target sequent has a POPWIP proof. The [model proofs](proof/model/) construct a model of the intended
theory from nonhalting and, in the other direction, give three explicit
assignments that validate every row while separating 0 from 1. These
assignments exclude a halting run unconditionally in Lean. The formalisation
does not give a weak-base proof translation or an independence theorem.

| Machine | Combined theorem | Model replay |
| --- | --- | --- |
| PA140 | [verified140](proof/model/PA140/Converse.lean) | [20 modules](proof/logs/PA140-model.log) |
| Z2_141 | [verified141](proof/model/Z2_141/Converse.lean) | [20 modules](proof/logs/Z2_141-model.log) |
| ZF145 | [verified145](proof/model/ZF145/Converse.lean) | [27 modules](proof/logs/ZF145-model.log) |

[PA replay](proof/logs/PA140.log) · [Z₂ replay](proof/logs/Z2_141.log) · [ZF replay](proof/logs/ZF145.log)

## Decoder search

With a GNU C++20 compiler, run `sh search/reproduce.sh` from a machine's
directory. This uses the shared [search code](search/) and the selected
tree or seed for that machine. All three also include longer
`sh search/rediscover.sh` runs. Search trajectories may vary by compiler.
Verification uses only the selected program and layout.
