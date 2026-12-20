# A 154-state binary machine for second-order arithmetic

R. Gutin · 20 December 2026

Start the [machine](source/machine.tm) in state 0 on a blank, two-way infinite tape. There are two symbols, 0 and 1. A line gives the state, symbol read, symbol written, move and destination. Working states run from 0 through 153. The sole halt edge is `44 0 0 L 154`.

[Z154.end_to_end](source/Verify154.lean) proves the following equivalence as its final conjunct.

```lean
((∃ t, (run compact t ⟨0,0,0⟩).q = 154) ↔
 ∃ d : List Second.Instance, Second.check d = true)
```

The other conjuncts check the exact text of the table, 308 transitions, 154 working states, valid destinations, a unique halt edge and accessibility of every label in the control graph. Graph accessibility lets each step choose either read symbol. It makes no claim that one blank-tape run visits every state.

## What counts as a refutation?

The [checker](source/Certificate154.lean) accepts a finite list of ground instances whose propositional forms admit no satisfying assignment. `Second.finite_check` proves that existence of such a list is equivalent to [Second.Refuted](source/Ground.lean).

The target theory has induction and impredicative comprehension with both number and set parameters. [Conventional154.lean](source/Conventional154.lean) gives the equivalent nonhalting criterion using extensional models with equality in both sorts. Model existence uses Henkin semantics. The set sort need not contain every external subset of the number sort.

1. [Numerical.lean](source/Numerical.lean) proves that the table halts exactly when the ten rules below generate 2. [Literal154.lean](source/Literal154.lean) recovers the full text from the transition table.
2. **Halting implies refutation.** If there is no refutation, [the countable model theorem](source/Define154.lean) gives a model. [Realize154.lean](source/Realize154.lean) and [Quant154.lean](source/Quant154.lean) interpret the rules in it and exclude generation of 2.
3. **Refutation implies halting.** If 2 is absent, [FromRows.lean](source/FromRows.lean) builds a quotient. [Universe154.lean](source/Universe154.lean) constructs a domain with definable predicates and [Lower.lean](source/Lower.lean) recovers a model of arithmetic. [Backward.lean](source/Backward.lean) applies soundness. The [proof guide](Transfer.md) explains the two logical reductions.
4. [EndToEnd.lean](source/EndToEnd.lean) combines the two directions. Separately, [Standard154.lean](source/Standard154.lean) uses Lean's `Nat` and `Nat → Prop` to prove `Z154.never_reaches_154`. Neither direction relies on that standard model. The latter corollary is external to Z₂.

## How the decoder lost a state

The ten rules and their order are identical to those in the 155-state machine. Its decoder used two trees, one for the program and one for the four-symbol header `ZC*+`. Changing the grouping of that header from `((Z(C*))+)` to `(Z(C(*+)))` made another state share possible after rebracketing the program. Both trees are read with branch 1 first.

| Quantity | 155 states | 154 states |
|---|---:|---:|
| Postfix symbols in the program | 176 | 176 |
| Distinct internal subtrees including the header | 75 | 74 |
| Slots entered on 1 | 40 | 40 |
| Slots entered on 0 | 40 | 40 |
| Shared pairs | 18 | 19 |
| Decoder states | 62 | 61 |
| Retained states | 93 | 93 |

The [selected layout](decoder/selected.layout) uses state 153 for both the new header and the program fragment `(*(*+))`. State 63 writes 1 before entering it from the header path. State 149 writes 0 before entering it from the program path. State 153 steps right to reread that bit. Each of the four paths preserves both bits and ends one cell to the left of the starting head.

| Previous bit | Current bit | States visited in order | Subtree or terminal reached |
|---|---|---|---|
| 1 | 1 | 153 → 78 → 61 → 73 → 72 → 60 | `Z` |
| 1 | 0 | 153 → 141 → 98 → 78 | `(C(*+))` |
| 0 | 1 | 153 → 78 → 71 → 62 | `*` |
| 0 | 0 | 153 → 141 → 140 → 71 | `(*+)` |

[Z154.shared_153](source/Relay154.lean) proves all four paths with arbitrary surrounding tape lists. The [packing theorem](packing/) gives $40+40-19=61$ as the minimum for these particular trees under the specified sharing rule. It places no lower bound on other programs, bracketings or machine architectures.

### Blank-tape execution

The changed header moves the entry address from 598 to 342. After 434,494 steps the machine is in state 127 at position −10 with 581 marked cells. The [startup proof](source/Startup.lean) and [entry check](source/Origin.lean) establish the new configuration. The seven stored register values are `0, 0, 9, 0, 31, 0, 49` with 444 padding marks. The [prelude](source/Launch.lean) now ends its initial batch at 41. [Ready133.lean](source/Ready133.lean) verifies that the discarded initial data cannot cause an early halt.

The [independent replay](replay.log) reconstructs the literal table from the layout and checks 2,344 nonterminal instructions, 3,440 controller phases and 3,482 gate visits. It also checks 768 ordinary register cases, 600 installation cases and one invalid borrow.

## The ten rules

Write $p(x,y)=(x+y)(x+y+1)/2+y$, $I(x,y)=2p(y,x)$ and $E(x,y)=I(x,y)+1$. Application $xy$ denotes $I(y,x)$ and the pair $[x,y]$ denotes $E(y,x)$. The atom $x\sim y$ denotes $I(x,y)$ and an implication $u\Rightarrow v$ denotes $E(u,v)$. The [postfix text](source/word.txt) uses `A B C Z` for $a,b,c,0$, `*` for $I$ and `+` for successor. [Gate42.lean](source/Gate42.lean) proves its exact stack effect.

Abbreviate $Hx=1x$, $K(a)=a\,0$, $D(x,y,t)=0[[x,y],t]$, $Q(b)=[0,b+1]$, $W(b,c)=[0,I(b,c)]$ and $R(a)=[0,E(0,a)]$. In M, the name $2=1\,0$ is written `Z++`. In D, the projection marker is 1.

| Row | Instance in program order |
|---|---|
| J | $Q(b)c\sim H(b[c,W(b,c)])$ |
| D | $0[1,[c,b]]\sim c$ |
| L | $(a\,1)c\sim 0[R(a),H[c,b]]$ |
| B | $D(c,b,ac)\sim D(c,b,ab)$ |
| G | $(c\sim a)\Rightarrow((b\sim a)\Rightarrow(b\sim c))$ |
| F | $[cb,ab]\sim[c,a]b$ |
| K | $a(cb)\sim(ac)b$ |
| H | $(b\sim c)\Rightarrow(a\sim D(c,b,a))$ |
| M | $0\sim D(Q(b)c,2,b[c,a])$ |
| P | $(c\sim a)\Rightarrow(K(a)b\sim[c,b])$ |

Start with 0. Add the instances for natural $a,b,c$ with $c>0$. P additionally requires $a>0$. Close under detachment, inferring $v$ from $u$ and $u\Rightarrow v$. The target 2 as an atom is $0\sim1$.

## Reproduce

Use Lean 4.35.0, the matching `leanchecker` and Python 3.9 or later. From this directory run

```sh
sha256sum -c SHA256SUMS
(cd decoder && python3 -B replay.py)
python3 build.py
python3 negative.py
```

The [clean build](verification.log) compiles all 148 Lean modules and replays them with `leanchecker`. Set `NJ=4` for up to four compilation jobs and three concurrent replay batches. No compiled objects or external Lean libraries are required. The final equivalence depends only on `propext`, `Classical.choice` and `Quot.sound`. The table round trip, halt instruction and program text checks use no axioms.

The [mutation tests](negative.log) alter temporary copies of the input files and invoke Lean directly, bypassing the Python hash guard. The [packing proof](packing/) and [search reproduction](search/) have separate commands and are independent of the machine theorem.
