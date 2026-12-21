# Zermelo–Fraenkel set theory in 145 states

R. Gutin · [Fusion architecture](../../) · [Earlier ZF147 machine](https://github.com/wlad-svennik/notes/tree/5533d475d9c258d52d3a1696c6253b437b61777e/fusion/machines/ZF147)

[Binary table](machine.tm) · [Eight rows](word.txt) · [Equations](formulas.py) · [Wiring](selected.layout) · [Joint paper](../../paper/Fusion_Three_Theories.pdf)

Start in state 0 on a blank two-way tape. There are 290 transitions and
one halt edge, `44 0 0 L 145`. The interpreter looks for a POPWIP proof
of $\vdash 0\sim 1$. Section ZF of the paper proves the connection with
inconsistency of ZF.

## What changed

Put $Q(c)=[0,c]$, $T(x,y)=0[x,y]$ and $d=Q(c)$. For $a,b\geq 0$ and $c>0$,
the new storage sequent is

$$
\vdash T(s,v)\sim(0[c,b])v,
\qquad s=T(d,Q([c,b])),\qquad v=T(T(d,a),b).
$$

The lookup $T(d,Q([c,b]))$ supplies the code. Two successive readings
starting at $d$ supply the argument $v$ for the stored function. In the point structure, put
$B_d=\{T(d,y): y\in V\}$ and $C_{d,t}=\{T(u,t):u\in B_d\}$.
One code $s\in B_d$ has prescribed values throughout $C_{d,t}$, where
$t$ is the point of $b$. This distinction lets the converse model keep
the code outside the domain on which its values are prescribed. Varying
the action of $b$ at fixed $t$ gives the subset tests.

The [comparison](compare.py) checks the earlier 42-symbol row and the
new 55-symbol row independently. The last seven rows agree byte for byte.
The whole program grows from 152 to 165 postfix symbols. Section ZF 9
explains the diagonal contradiction in a different proposed shortcut
that simply dropped $H$ from the earlier row.

## Where the two states went

The 147-state machine used 53 decoder states. Changing the storage
sequent gave a first valid layout with 52. Keeping the same 165-symbol
program and changing the wiring gave a second layout with 30 left
slots, 33 right slots and 12 shared pairs. This gives $30+33-12=51$
decoder states including reset, plus 93 fixed states and one comparison
state, for 145 in all.

For example, at local decoder state 33 on bit 0, paths ending in
`0000` and `1000` return the symbol `A`. Paths ending in `0110` return
local state 32. The [route checker](../../engine/routes.py) follows
all 334 branch occurrences. Of these, 264 read no earlier bit, 49 go
back one cell and 21 go back two cells. The first layout needed one
three-cell lookback.

## Verification

From this directory run `sh verify.sh` to repeat the [finite checks](checks.log).
With GNU C++20, `sh search/reproduce.sh` reconstructs the layout from the
selected tree. The longer `sh search/rediscover.sh` searches from the
saved initial population with seed 238. Search results can vary across
compilers. Neither search is needed to check the machine.

From here, with Lean 4.35.0 and leanchecker on the path, run

```sh
cd ../../proof
python3 -B build.py ZF145
```

[Kernel replay](../../proof/logs/ZF145.log) · [Literal theorem](../../proof/instances/ZF145/Verify.lean) · [POPWIP](../../proof/POPWIP.lean) · [Point quotient and bounds](Points.lean) · [Proof scope](../../proof/)

[Both directions in Lean](../../proof/model/ZF145/Converse.lean) · [Model replay](../../proof/logs/ZF145-model.log)
