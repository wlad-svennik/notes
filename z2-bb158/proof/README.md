# A 158-state binary machine for second-order arithmetic

R. Gutin · 19 December 2026

The [binary machine](source/machine.tm) starts in state 0 on a blank two-way tape. Working states are numbered 0 through 157. State 158 is the halt label. The sole halt edge is `44 0 0 L 158`.

The machine halts if and only if full two-sorted second-order arithmetic $Z_2$ has a finite refutation. The last conjunct of [Z158.end_to_end](source/Verify158.lean) is

```lean
((∃ t, (run compact t ⟨0,0,0⟩).q = 158) ↔
 ∃ d : List Second.Instance, Second.check d = true)
```

The theorem also checks the literal table text, 316 transitions, 158 working states, valid rows, one halt edge and graph accessibility. Accessibility allows either read symbol at each step and makes no claim about visiting every state from the blank tape.

## Proof

1. [Numerical.lean](source/Numerical.lean) proves that the machine halts exactly when the ten rules below generate 2. [Literal158.lean](source/Literal158.lean) recovers the complete input text from the table.
2. **Halting implies refutation.** Assuming there is no refutation, [the countable model theorem](source/Define158.lean) gives a countable model. The [interpretation of the rules](source/Realize158.lean) then prevents generation of 2.
3. **Refutation implies halting.** If 2 is absent, [the quotient construction](source/FromRows.lean) first keeps two points distinct and then chooses a marker different from zero. This gives [a universe of definable predicates](source/Universe158.lean) from which [the arithmetic interpretation](source/Lower.lean) builds a model. [Backward.lean](source/Backward.lean) concludes by contradiction. See the [proof guide](Transfer.md).
4. [EndToEnd.lean](source/EndToEnd.lean) combines the two directions. [Certificate158.lean](source/Certificate158.lean) proves that the Boolean checker accepts exactly the finite unsatisfiable lists of ground instances.

The theory has induction and impredicative comprehension with number and set parameters. [Conventional158.lean](source/Conventional158.lean) also gives the equivalence for extensional models with equality in both sorts. The model quantifiers use Henkin semantics. The set sort need not contain every external subset of the number sort.

As a separate corollary in Lean, [Standard158.lean](source/Standard158.lean) uses `Nat` and `Nat → Prop` to prove `Z158.never_reaches_158`. Neither direction above uses that model. This is an external proof and makes no claim that $Z_2$ proves its own consistency or that 158 states are minimal.

## How the decoder shrank

There are 93 retained states and 65 decoder states. The program has 177 postfix symbols. State 40 on 0 moves left to 120. State 120 on 1 moves right to 136, a decoder state reused for comparison. The reset from state 61 on 1 uses state 157. State 127 on 0 still writes 1 and moves left to 120. This keeps the startup path that failed in a different [158-state trial](https://github.com/wlad-svennik/notes/tree/main/z2-bb159/proof/search/).

The [independent replay](replay.log) rebuilds the table from the [saved layout](decoder/selected.layout) and [ten formulas](decoder/rules.py). It reaches control address 598 in state 127 after 430,128 blank-tape steps. The controller checks cover 2,345 nonterminal instructions, 3,441 phases and 3,484 gate visits. Register checks include 768 ordinary and 600 installation cases. The Lean proof uses the literal table directly.

## The program

Write $p(x,y)=(x+y)(x+y+1)/2+y$, $I(x,y)=2p(y,x)$ and $E(x,y)=I(x,y)+1$. Application $xy$ denotes $I(y,x)$ and the pair $[x,y]$ denotes $E(y,x)$. The atom $x\sim y$ denotes $I(x,y)$ and an implication $u\Rightarrow v$ denotes $E(u,v)$. In the [postfix text](source/word.txt), `*` combines two entries by $I$, and `+` increments the current entry. Raw names 0 and 1 are also used as maps.

Use $Hx=1x$, $K(c)=c\,0$, $D(x,y,t)=0[[x,y],t]$, $Q(a)=[0,a+1]$, $W(a,c)=[0,I(c,a)]$ and $R(a)=[0,E(a,0)]$. The name $2=1\,0$ is spelled `Z++` in both D and M. The [Lean definitions](source/Gate42.lean) include the exact postfix evaluation.

| Row | Instance |
|---|---|
| L | $0[R(a),H[c,b]]\sim a(Hc)$ |
| J | $H(a[c,W(a,c)])\sim Q(a)c$ |
| H | $(c\sim b)\Rightarrow(a\sim D(c,b,a))$ |
| F | $[ca,ba]\sim[c,b]a$ |
| B | $D(c,b,ac)\sim D(c,b,ab)$ |
| K | $b(ca)\sim(bc)a$ |
| G | $(c\sim a)\Rightarrow((c\sim b)\Rightarrow(a\sim b))$ |
| D | $0[2,[c,b]]\sim c$ |
| M | $D(Q(a)c,2,a[c,b])\sim 0$ |
| P | $(c\sim a)\Rightarrow(K(c)b\sim[a,b])$ |

Start with 0, add the displayed instances for natural $a,b,c$ with $c>0$, and close under detachment. P additionally requires $a>0$. The target 2 as an atom means $0\sim1$.

## Reproduce

From this directory use Lean 4.35.0, the matching leanchecker and Python 3.9 or later.

```sh
sha256sum -c SHA256SUMS
(cd decoder && python3 -B replay.py)
python3 build.py
python3 negative.py
```

The [clean build](verification.log) compiles all 147 Lean modules and replays them with leanchecker. Set `NJ=3` to run up to three compilation jobs concurrently. No precompiled objects are included. The final equivalence uses only `propext`, `Classical.choice` and `Quot.sound`. The literal table round trip and the program text check use no axioms.

The [mutation tests](negative.log) change one transition and one program symbol in temporary copies. They call Lean directly, bypassing the Python input hashes. Lean rejects each modification.
