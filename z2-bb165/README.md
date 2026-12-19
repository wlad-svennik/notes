# Z₂ in 165 working states

R. Gutin · 19 December 2026

The [165-state binary Turing machine](Z2_165.tm) halts on an all-zero tape if and only if full two-sorted second-order arithmetic $Z_2$ has a finite refutation. The [Lean theorem `Z165.end_to_end`](proof/source/Verify165.lean) starts with the literal transition table and ends with a Boolean checker for finite refutations.

Start in state 0 on a two-way infinite tape. Each of the 330 lines gives the current state, read bit, write bit, direction and next state. Labels 0 through 164 are working states. The only transition into halt is `44 0 0 L 165`.

## How fourteen states were saved

| Machine | Rule schemata | Postfix symbols | Decoder | Other states | Total |
|---|---:|---:|---:|---:|---:|
| [Earlier version](../z2-bb179/) | 16 | 247 | 86 | 93 | 179 |
| Intermediate version | 12 | 204 | 76 | 93 | 169 |
| This version | 12 | 204 | 72 | 93 | **165** |

First, the diagonal gate doubles as a projection, one rule handles both prefixing and congruence, and the interpretation constructs a new fixed point and a corrected gate. This gives a twelve-rule program. The final four states came from reversing the operands of application and pairing while retaining the order in atoms and implications, changing the presentation of the rules, and compressing the resulting program tree.

For example, `BC*` represents the term $cb$ or the formula $b\sim c$. The two interpretations of the same integer let the program reuse more pieces of the decoder. The [new tree](proof/decoder/selected.layout) has 86 distinct forks, 14 pairs of which share a state. The [matching bound](proof/decoder/README.md) certifies 72 decoder states for this tree and sharing method. Global minimality remains open.

See the [twelve rules and mathematical argument](proof/README.md), the [exact program](proof/source/word.txt) and the [independent reconstruction](proof/decoder/replay.py).

## What Lean verifies

[`Z165.end_to_end`](proof/source/Verify165.lean) proves the transition text round trip, working-state count, validity, unique halt edge, graph accessibility and the equivalence for arbitrary run lengths. The [refutation checker](proof/source/Certificate165.lean) uses ground instances. The [extensional formulation](proof/source/Conventional165.lean) includes induction and impredicative comprehension for all formulas with parameters. Models use Henkin semantics.

A [separate corollary](proof/source/Standard165.lean) uses the standard model in Lean to prove nonhalting. The two directions of the [equivalence](proof/source/EndToEnd.lean) are independent of this corollary. All results are external to $Z_2$.

## Reproduce the checks

Use Lean 4.35.0, the matching `leanchecker` and Python 3.9 or later. From this directory run

```sh
sha256sum -c SHA256SUMS
cd proof
sha256sum --quiet -c SHA256SUMS
python3 build.py
python3 negative.py
(cd decoder && python3 -B replay.py)
```

The [Lean archive](Z2_165_Lean.zip) contains the same files as `proof/` under `Z2_165_Lean/`. No compiled modules or external libraries are required. The [verification log](proof/verification.log) records the axiom audit and replay of all 150 modules. The [negative controls](proof/negative.log) change a write bit and a program symbol. Lean rejects both. The [independent checks](proof/replay.log) cover 432,108 startup steps, 2,730 nonterminal register instructions and 4,008 controller phases.

The [179-state package](../z2-bb179/) remains available with its original paper, simulation notes and proof. Its table and calculus belong to that earlier version.
