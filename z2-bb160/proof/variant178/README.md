# A second 160-state machine using 178 symbols

R. Gutin · 19 December 2026

This alternative [transition table](source/machine.tm) has the same 160-state count as the [main construction](../README.md). It uses a different ten-row program, with 178 symbols instead of 179. The first row is the only line that changes in [word.txt](source/word.txt).

The main proof and this proof are separate projects with identical module names. From this directory use `python3 build.py`, `python3 negative.py`, `python3 -B packing/check.py` and `(cd decoder && python3 -B replay.py)`. Each project needs its own build directory. The [verification log](verification.log), [negative controls](negative.log) and [finite tests](replay.log) belong to this table. [Verify160](source/Verify160.lean) states the exact text, count and certificate equivalence for this project.

## How one symbol disappears

Keep the notation and the last nine schemata from the main construction. Replace the graph code by $R(c)=[0,I(0,c)]$ and row L by

$$
c(Hb)\sim 0[R(c),H[c,b]].
$$

Here $c>0$. The raw name $c$ supplies both the function and the first coordinate of the packed argument. The even tag $I(0,c)$ can be distinguished from the witness tag $I(c,a)$ by its first decoded coordinate, because $c>0$. See [Realize160](source/Realize160.lean) and [Quant160](source/Quant160.lean).

In the forward direction this costs an extra argument in the proof. The [lemma `chooseId`](source/FromRows.lean) gives a positive name for the identity function with any prescribed point. Given a represented map $f$ whose range contains a designated pure point $p$, choose $y$ with $f(y)=p$. Compose a name of $f$ with a name for the identity whose point is $y$. The resulting name acts as $f$ and has point $p$. We can therefore store $f$ at arguments of the form $H[p,t]$ by the new L. [Universe160](source/Universe160.lean) chooses $p$ so that $[p,t]$ always differs from the raw zero point.

Write $e=Hz$ as in the main proof. On pure inputs $h$, select $s(h)=H[p,t]$ with $Ht=h$. The identity map has $p$ in its range, so its code witnesses injectivity of $s$. Use $s(h)$ with pure $h\ne e$ as the small domain. Its zero is $s(s(e))$. We have reserved the input $e$, where a helper function can be assigned the value $p$ without changing its required behavior on the domain. For a pure-valued map $f$, assign $g(e)=p$ and $g(h)=f(s(h))$ elsewhere. This makes $g$ eligible for storage and supplies the desired code on all small inputs. See [Arithmetic160](source/Arithmetic160.lean), especially `storeSm` and `put`.

## Physical checks

The blank run reaches the register checkpoint after 431,118 steps. The controller has 2,371 nonterminal instructions and 3,480 phases. The graph of shared subtrees still uses 66 states and one comparison state. The [separate packing proof](packing/README.md) verifies the restricted minimum for this layout. There is no claim of global minimality.

The sole halt edge is `44 0 0 L 160`. The SHA-256 of this table is

```text
08ea4e774b3698030ed8755ee6b96b5e80fe7504a192954b174c47fc8106c571
```

## Further reduction attempts

The [local search](search/README.md) checked this variant separately. None of the 8,515 controller merges or 18,079 deletions of a state with one incoming transition and one further edit gave a smaller controller in this search.
