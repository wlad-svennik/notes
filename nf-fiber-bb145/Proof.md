# The shorter fiber rule

R. Gutin · 18 December 2026

Write application by juxtaposition and put $Q(a,b)=(H a)b$. In the seven-rule algebra $Q(a,a)y=y$. The [new seventh rule](proof/FiberLogic.lean) says that for each selector $s$ there are a sample $u$ and a reader $w$ such that for all $x$,

$$
Q(su,\ s(H(sx)))(sx)=w(Hx).
$$

For example, if $s(H(sx))=su$, the rule gives $w(Hx)=sx$. The same reader works for every such $x$. Thus the selected fiber is

$$
D=\{z\in\operatorname{ran}s : s(H z)=su\}.
$$

The former rule used $s(H(s(zJ)))$ and recovered the sample by applying the reader to $J$. Removing the inner applications saves four symbols. Naming the sample separately saves one more.

## Two names from the same syntax

Let $I$ be the even application code and $E(a,b)=I(a,b)+1$. The new row encodes $u$ as $E(a,1)$ and $w$ as $E(a,0)$, where $a>0$ codes the selector. The last row is discarded at $a=0$. Neither name collides with a separator $E(1,I(b,c))$ because $c>0$ makes $I(b,c)$ positive and even. Tags have first coordinate zero.

In [FiberRows.lean](proof/FiberRows.lean) the two diagonal separator indices $I(a,a)$ and $E(0,a)$ have the same second projection and opposite parity. The diagonal separator law already follows from the identity test. Its two free names therefore supply the reader and sample. [FiberModel.lean](proof/FiberModel.lean) carries them through the quotient. [EndToEnd.lean](proof/EndToEnd.lean) identifies nonhalting with existence of a model of the resulting system.

## From a model to full CS

Call a set strong if its singleton map has an internal graph. [StrongFiber.lean](proof/StrongFiber.lean) constructs the graph on $D$. For $z=sx$ in the fiber, the pair produced by the reader is $(w(Hx),\{z\})=(z,\{z\})$. The set construction uses the representation of $H$ through the constant operation $K$.

Given an internal injection $X\hookrightarrow TX$, where $TX$ is the singleton image of $X$, use the grid $Y=\mathcal P(N\times X)$. Here $N$ consists of Frege natural numbers. There is an [internal injection](proof/IndexSpace.lean) $i:Y\hookrightarrow TY$. Write $p=\operatorname{push}(x,a)$ for the grid with first row $\{x\}$ and subsequent rows those of $a$. Deleting the first row recovers $a$.

The [selector](proof/ShiftSelector.lean) has only values $Ka$ with $a\in Y$. If $i(p)=\{b\}$ it sends $p$ to $Kb$. It is injective on $Y$. On input $H(Kb)$ it [decodes](proof/DecodeShift.lean) $p$, deletes its first row and returns $Ka$. The branches are disjoint by the [grid exclusion lemma](proof/GridTail.lean).

Now fix any selected value $su=Ka$. For each $x\in X$, set $p=\operatorname{push}(x,a)$ and **take $z=sp$**. Then $z$ belongs to the range automatically and

$$
s(H z)=s(H(Kb))=Ka=su.
$$

The [embedding](proof/AllCovered.lean) $T^3X\hookrightarrow D$ sends $\{\{\{x\}\}\}$ to $sp$. Injectivity follows first from injectivity of $s$ on the grid, then from the first row. This uses three singleton lifts where the earlier proof used four. [Descent](proof/FiberCover.lean) makes $X$ strong. A bijection in particular gives the required injection, so [NFCSLower145.lean](proof/NFCSLower145.lean) yields consistency of full NF+CS.

## The converse

The earlier [tower construction](proof/InjectionTower146.lean) and [inverse-image argument](proof/Preimage146.lean) supply an NF model in which every set admitting a surjection from its singleton image is strong.

Put $R=\operatorname{ran}s$. If $z\mapsto s(H z)$ on $R$ misses some $su$, choose that $u$ and the constant reader with the failure value $J$. Otherwise $\{z\}\mapsto s(H z)$ maps $TR$ onto $R$. The singleton graph on $R$ then gives a [reader](proof/Surjection.lean) returning $sx$ at $Hx$. [Filtering](proof/Filter.lean) restricts it to the chosen fiber and returns $J$ elsewhere. The marked algebra makes a failed test return $J$. These cases give the rule in [FromSurjection.lean](proof/FromSurjection.lean).

[Verified145.lean](proof/Verified145.lean) combines the two implications. [FiniteMahlo145.lean](proof/FiniteMahlo145.lean) then uses the same equiconsistency and finite-support theorems as the previous machine.
