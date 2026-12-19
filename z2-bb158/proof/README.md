# A 158-state candidate for second-order arithmetic

R. Gutin · 19 December 2026

The [binary machine](source/machine.tm) starts in state 0 on a blank two-way tape. Working states are numbered 0 through 157. State 158 is the halt label. The sole halt edge is `44 0 0 L 158`.

## Verification status

* [Numerical.lean](source/Numerical.lean) proves `Z158.table_checked`. The 316 transitions define a valid, graph-accessible machine with one halt edge. It halts exactly when the ten-rule system below generates 2.
* [Transfer.lean](logic/Transfer.lean) proves `Z158.refutation_of_halts`. If the machine halts then there is a finite refutation of full two-sorted second-order arithmetic. The [refutation predicate](logic/Ground.lean) asks for a finite unsatisfiable list of ground instances. [The interpretation](logic/Realize158.lean) checks every rule in the direction used by this theorem.
* For the converse, [Positive.lean](logic/Positive.lean) checks application congruence on positive names, uniqueness of the positive representative of zero up to equivalence, and separation from 1. The rest of the [transfer argument](Transfer.md) is written mathematics. **The converse from a refutation to halting has not been verified end to end in Lean for this table.** The [159-state construction](https://github.com/wlad-svennik/notes/tree/main/z2-bb159/) has a complete two-direction Lean proof.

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
sh logic/check.sh
```

The [machine build](verification.log) and [logical checks](logic/verification.log) are separate. The second command involving Lean uses the object files produced by the first. No precompiled Lean modules are included.

All 123 machine modules compiled and the axiom audit passed. The additional leanchecker replay of the machine modules was stopped at the time limit. The separate 13-module logic replay completed.
