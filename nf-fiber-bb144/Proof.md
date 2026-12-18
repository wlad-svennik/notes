# Reading the value of a constant function

R. Gutin · 18 December 2026

Write application by juxtaposition, associated to the left. The equality test is $\delta_b a=(H b)a$, with $\delta_b b\,y=y$. For a constant function $K b$ we have $(K b)y=b$ for every $y$.

Suppose $s x=K b$ and $s(H(s x))=s u$. The [145-state machine](../nf-fiber-bb145/) required a reader returning the whole function $K b$ on input $H x$. The new reader returns just $b$ on input $x$. Indeed, the new [seventh rule](proof/FiberLogic.lean) says that for each $s$ there are $u,w$ such that for every $x$,

$$
\delta_{s u}\bigl(s(H(s x))\bigr)\,\bigl((s x)s\bigr)=w x.
$$

Under our two assumptions this gives $w x=(s x)s=(K b)s=b$. We can recover $s x$ as $K(w x)$. The same calculation works for every selector whose values are constant functions. This restriction is sufficient because [the selector used to prove CS](proof/ShiftSelector.lean) has exactly this property.

## How the word encodes the rule

Write $I(a,b)$ for the even application code and $E(a,b)=I(a,b)+1$. In the final row take $a$ to code $s$ and $b$ to code $x$. The reader has code $E(a,1)$ and the sample has code $E(a,E(0,c))$. For $a,c>0$, these names are distinct because $E(0,c)$ is odd and greater than one. Neither name can coincide with a tag $E(0,t)$ or a separator $E(1,I(v,t))$. All positive $c$ give the same sample in the [interpretation](proof/FiberLogic.lean). The [reverse construction](proof/FiberRows.lean) takes $c=1$ and reuses the two diagonal separator names. The diagonal case already follows from the identity test.

The third variable also protects the end of each batch. At $a=0$ the controller compares $c$ with $E(r_S(0,b,c),b)$. Because the sample contains $c$, the latter is strictly larger. Thus the comparison always fails as required. The theorem `Gate42.dropped` in [Gate42.lean](proof/Gate42.lean) proves this directly.

The order is now K, D, L, X, G, F, S. Reordering the first six rules and changing the last one lets the [decoder](layout.json) share more transitions. The word grows by two symbols while the decoder loses one working state.

## From the machine to full CS

The [machine theorem](proof/Numerical.lean) translates a run on the blank tape into derivability in the numerical calculus. [FiberModel.lean](proof/FiberModel.lean) constructs a model of the seven rules from nonhalting. For a selector with constant-function values, consider the set

$$
D=\{z\in\operatorname{ran}(s)\mid s(H z)=s u\}.
$$

For $z=s x$ in $D$, we have $w x=z s$. Form the graph of pairs $(a,\{z\})$ with $z=s x\in D$ and $a y=w x$ for every $y$. This is stratified. The variables $x,z,w x$ have the same type, and $a$ and $\{z\}$ have the next type. Since $z$ is constant, extensionality gives $a=z$. Conversely every $z\in D$ contributes such a pair. Hence this graph is the singleton map on $D$, so $D$ is strongly Cantorian. See [StrongFiber.lean](proof/StrongFiber.lean).

For any internal injection $X\hookrightarrow TX$, where $TX$ is the singleton image, use the grid $Y=\mathcal P(N\times X)$ and the selector constructed in [ShiftSelector.lean](proof/ShiftSelector.lean). Its values are all $K a$ with $a\in Y$. Given the selected value $s u=K a$, insert $x\in X$ as the first row of $a$ to get $p$. Then $s(H(s p))=K a$, so $s p\in D$. The injection $T^3 X\hookrightarrow D$ sends $\{\{\{x\}\}\}$ to $s p$. It is one-to-one by injectivity of $s$ on the grid and uniqueness of the inserted first row. [AllCovered.lean](proof/AllCovered.lean) verifies the constant-function hypothesis and this injection. [FiberCover.lean](proof/FiberCover.lean) descends to $X$. A bijection gives an injection, yielding [full CS](proof/NFCSLower144.lean).

## From full CS to nonhalting

The [tower construction](proof/InjectionTower146.lean) and [inverse-image argument](proof/Preimage146.lean) give a model in which every set admitting an internal surjection from its singleton image is strongly Cantorian. Fix any $s$, and write $R=\operatorname{ran}(s)$.

If $z\mapsto s(H z)$ on $R$ misses $s u$, choose that sample and the constant reader $K J$. The failed test in the marked algebra always returns $J$. Otherwise the map $\{z\}\mapsto s(H z)$ sends $TR$ onto $R$. The singleton graph on $R$ supplies a reader $r$ satisfying $r(H x)=s x$. The action combinator then gives

$$
(G r (K s))x=(r(H x))((K s)x)=(s x)s.
$$

Choose $u=J$. The [filter](proof/Filter.lean) returns this value when $s(H(s x))=s J$ and $J$ on all other inputs. This constructs the required reader for arbitrary $s$ in [FromSurjection.lean](proof/FromSurjection.lean).

[Verified144.lean](proof/Verified144.lean) combines the implications. [FiniteMahlo144.lean](proof/FiniteMahlo144.lean) includes the exact transition table and the transfer to the finite Mahlo levels in the same theorem.
