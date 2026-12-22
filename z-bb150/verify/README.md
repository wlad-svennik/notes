# Replaying the eight-row machine

R. Gutin

Use Python 3.10 or later with assertions enabled. Only the standard library is required. From the package root run

~~~sh
python3 -B verify/verify.py machine
~~~

The four inputs are `machine.tm`, `word.txt`, `layout.txt` and `db.json`. The search and its random seeds are unnecessary for replay. Each line of the binary table gives current state, symbol read, symbol written, direction and next state. Start in state 0 on a blank two-way tape. With $n$ working states the sole halt edge is `44 0 0 L n`. Graph reachability is a structural check and makes no assertion that every state occurs during the blank-tape run.

## What the script checks

1. The [schema expander](formulas.py) builds eight numerical expression trees. The [main verifier](verify.py) checks every database option against the menu for its schema and determines the specific storage equation selected by the layout. It lists variable exchanges and conclusion reversals by **original schema number**. Physical order is a separate list. Every schema occurs once. The last physical row bears the extra guard $a>0$. The audit reports the corresponding restriction in the original notation.
2. [Assembly](assemble.py) reproduces the selected word and the table byte for byte over the checked 93-state portion of the NF130 template. Launch uses address 598 or the three-transition variant at 342. The count of added states includes any separate comparison state.
3. [One replay](check.py) uses indexed instructions, a set of marked cells, explicit lists of window bits and joined register supports. [An independent replay](crosscheck.py) uses symbolic continuations, two unbounded integers for the tape, big-endian windows and separate instruction/support pairs. It has no project imports. Both simulate the full startup. The main verifier checks an isomorphism of the two instruction graphs, compares every outgoing window and matches each route's length and ordered extra tests.
4. The replays check the unary engine, the first cursor installation and all 80 shifted observations before epoch 2. The proof for files of arbitrary length is in [Unary.md](Unary.md). The proof from register instructions through exhaustive proof enumeration is in [Bridge.md](Bridge.md).
5. [Formula tests](formula_tests.py) compare postfix values against direct arithmetic. [Command tests](command_tests.py) exercise examples on the register graph. [Enumeration tests](enumeration_tests.py) test the builder for all 60 legal instances with $0\le a,b\le1$ and $1\le c\le2$. They also check sample detachments, observation timing and 11,915 epoch cursors. [Fault tests](negative.py) reject seven altered inputs, including premature halts, a changed instruction stream, a malformed premise and a spurious startup alarm.

A successful run certifies the finite checks. The written inductions explain why the literal table halts exactly when the selected numerical calculus derives $I(0,1)$. Relating that statement to consistency needs the separate mathematical interpretation for the selected calculus. The machine-to-calculus argument includes size bounds for finite witnesses. The [Lean proof](../proof/) independently checks the machine and both model arguments. A formal proof translation over elementary arithmetic remains open.

## Reading the storage equation

The first two output lines identify the selected variant and print its equation data before any reported renamings or reversals. The common notation and the exact remaining rows are in [Bridge.md](Bridge.md). For the opening equation use $d=Q(c)$, $s=T(d,Q(w))$, $v=T(T(d,t),y)$. The left side is $T(s,v)$. In the paired variants put $u=T(c(g),bv)$. The right side is $[u,v]$ for a final digit 0 or $[v,u]$ for 1, before the key suffix.

The selected `sl100-cb` uses $w=cb$, $(t,y)=(a,b)$, $g=D(c,b,cb)$ and right side $[u,v]$. The program uses all rows as displayed, in order 1, 3, 4, 2, 5, 6, 7, 8. The labels `slkij` use switch index k from the table below, raw inputs $(a,b)$ for i=0 and $(b,a)$ for i=1, and output order j. A reported A/B exchange then substitutes B for every A and A for every B in that row. If this row is last, the exchange places the extra positivity requirement on the original $b$. Otherwise both parameters are unrestricted. The allowed final positions and their precise guards are given in [Bridge.md](Bridge.md).

The general label `swkXij` selects the following options.

| Field | Meaning |
|---|---|
| `k` | 0 through 6 select $D(b,0,c)$, $D(c,b,cb)$, $D(c,b,cc)$, $D(c,b,c0)$, $D(1,b,c)$ $D(b,0,cb)$ and $D(b,c,c)$ respectively. |
| `X` | A, B, C or Z represents $x=a,b,c$ or $0$. |
| `i` | 0 selects $(t,y)=(a,ax)$. 1 selects $(t,y)=(ax,a)$. |
| `j` | 0 or 1 chooses the order of the output pair. |
| Suffix | None uses $w=[c,b]$. `-cb`, `-bc` and `-pairbc` use $cb$, $bc$ and $[b,c]$, respectively. |

The shorter name `avXj` is used for `sw4X0j`. The earlier experimental labels `pt` and `pair0` through `pair3` use $(t,y)=(a,b)$ and $w=[c,b]$. In `pt` the right side is $T(c,bv)$. In `pair0` and `pair1` use $g=D(1,b,c)$, and in `pair2` and `pair3` use $g=D(c,b,c)$. Even and odd digits use $[u,v]$ and $[v,u]$ respectively. These labels describe distinct numerical programs. Acceptance of a program by the verifier makes no claim about which theory its storage law interprets.

## Other replay options

The default `--program auto` requires a unique recognized program. Pass `--program` with the label printed on the first output line to pin it. The optional `--source FILE` compares the canonical expressions in schema order with a file of eight whitespace-separated words before applying the local exchanges, changes of direction and optional spelling $1=Q(0)$. The `--skip-tests` flag omits only the four supplementary test programs.

To run the independent finite check of the binary table against the literal word, use

~~~sh
python3 -B verify/crosscheck.py machine/machine.tm machine/word.txt verify/ZF_Fusion_157.tm
~~~

That command takes no layout or database. Use the main command above to verify assembly and formula expansion as well.

## Source

The replays, unary proof, assembler, templates and command tests adapt [the Fusion verification sources](https://github.com/wlad-svennik/notes/tree/main/fusion/engine). The reference tables are pinned by SHA-256 inside the code. The verifier prints separate hashes of the selected word and machine table. `ZF_Fusion_157.tm` supplies reference transitions only.
