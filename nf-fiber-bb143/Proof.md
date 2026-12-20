# A single reader and the finite-Mahlo transfer

## The new reader law

For a selector $s$, one needs both a sample $u$ and a function that can be read on the tester rows $H(sx)$. The key observation is that $J$ is never a tester row in the marked algebra. Therefore one can store $u$ in the reader itself at the spare input $J$.

Write application by juxtaposition, associated to the left, and put $D(a,b)=(Ha)b$. The new law is

$$
\forall s\;\exists w\;\forall x,\qquad
D\bigl(s(wJ),s(H(sx))\bigr)(sx)=w(H(sx)).
$$

The quantifier order matters. The same $w$ works for all $x$. A Skolem function $s\mapsto w_s$ remains, and the sample term is $w_sJ$. The separator $\sigma(a,b)$ for extensionality is independent of this reader.

[The packed theory](proof/FiberLogic.lean) also requires $JJ=J$, $J\ne G$, $J(Hx)y=x$, $Gfgx=f(Hx)(gx)$, $D(x,x)y=y$ and the separator law

$$
\forall b,c\;\exists v\;\forall a,\qquad
D(cv,bv)(ab)=D(c,b)(ac).
$$

## Constructing the reader from consistency

[InjectionTower146.lean](proof/InjectionTower146.lean) starts with syntactic consistency of NF+CS and obtains an NF model in which every set admitting an injection into its singleton image is strongly Cantorian. [Preimage146.lean](proof/Preimage146.lean) derives the corresponding principle for a surjection in the opposite direction. This argument establishes the existence of a suitable model. It does not require every model of NF+CS to satisfy those stronger principles.

Fix $s$ in the [marked algebra](proof/Marked.lean). Let $R$ be its range. The relevant map sends $\{z\}$ to $s(H z)$ for $z\in R$. There are two cases.

1. If the map misses some $su$, set $wJ=u$ and $wh=J$ for $h\ne J$. For every $x$ the test fails, so the left side returns $J$. The right side also returns $J$ because $H(sx)\ne J$.
2. If the map is onto, [rangeGraph](proof/Surjection.lean) gives the singleton graph on $R$. Choose $wJ=J$. At a tester row $Hz$ with $z\in R$, return $z$ when $s(Hz)=sJ$ and return $J$ otherwise. The test on the left now gives precisely the same result.

Why is the second prescription available as a set? At input $h$ compute $t=(Jh)J$. When $h=Hz$, this gives $t=z$. The term $t$ has a lower type than the desired output. The singleton graph allows us to select the unique $y$ with $(y,\{t\})$ on that graph. This returns $y=t$ at the required type. [PackedGraph.lean](proof/PackedGraph.lean) makes this selection only when $h\ne J$ and the test passes, with $J$ as the default. It supplies the stratification and proves totality. [PackReader.lean](proof/PackReader.lean) verifies the two cases, and [FromSurjection.lean](proof/FromSurjection.lean) constructs the packed model.

## Recovering the earlier reader

Starting with nonhalting, [Numerical.lean](proof/Numerical.lean) rules out generation of code 2. [FiberModel.lean](proof/FiberModel.lean) then constructs a saturated quotient. In it, fix $u=wJ$, $z=sx$ and $T_z=D(su,s(Hz))$. The earlier law requires a reader $r$ such that $rx=T_z(zs)$.

Put $Ka=J(Ha)$ and $P\circ Q=G(KP)Q$. The required reader is given by

$$
a=H(su)\circ s,\qquad b=Gw(Ks),\qquad r=(Gab)\circ s.
$$

Indeed $rx=T_z((w(Hz))s)$. On a hit the packed law gives $w(Hz)=z$. On a miss the splitting property of the quotient makes $T_z$ constant, so the argument of $T_z$ can be changed to $zs$. This proves the old law in both cases. [StrongFiber.lean](proof/StrongFiber.lean) and [AllCovered.lean](proof/AllCovered.lean) recover the strong Cantorian property for injecting sets. [NFCSLower143.lean](proof/NFCSLower143.lean) applies it to Cantorian sets and obtains consistency of first-order NF+CS.

## The machine

For the [numbering](proof/Words.lean), put $I(p,q)=(p+q)(p+q+1)+2p$ and $E(p,q)=I(p,q)+1$. With $s=C>0$ and $x=B$, the reader has address $E(C,0)$, its sample is $I(E(C,0),0)$ and the separator has address $E(C,I(C,B))$. These addresses remain disjoint even when $B=0$, since $I(C,B)>0$. [FiberRows.lean](proof/FiberRows.lean) proves the numerical recoding.

The word has 140 postfix symbols in the order G, X, K, D, L, F, S. The substring **CB\*\*+\*\*** occurs in both L and S. The layout shares decoder states across the two rules. [CheckWord.lean](CheckWord.lean) checks the literal text. The finite startup takes 431,118 steps. The following simulation and the equivalence with generation of 2 are unbounded. The finite Python tests are separate cross-checks.

## Exactly which Mahlo statement follows?

Let $T_n$ be ZFC plus the existence of an $n$-Mahlo cardinal, and let $T$ be ZFC with the scheme of all these axioms. The formalization uses level zero for inaccessibility. The companion theorem in NFUIAConsistent.lean proves that NF+CS and $T$ are equiconsistent. Applying the [direct halting theorem](proof/Verified143.lean) gives nonhalting exactly when $T$ is consistent.

For a particular proof in $T$, collect the finitely many scheme indices used and take their maximum, with zero for the empty set. Each larger level proves the axioms of the smaller ones. Thus the same conclusion is provable at one finite level. Conversely, each level is a subtheory of $T$. [FiniteLevels146.lean](proof/FiniteLevels146.lean) proves this for every sentence. Specializing to falsum gives

$$
M_{143}\downarrow\iff\exists n\in\mathbb N\;(T_n\vdash\bot),
\qquad
M_{143}\uparrow\iff\forall n\in\mathbb N\;\operatorname{Con}(T_n).
$$

The quantifiers are over external natural numbers. The theorem gives no particular fixed $n$ for which the machine recognizes exactly the refutations of $T_n$. It also leaves the consistency of the scheme undecided. The combined statement is [Fiber.verified143](proof/FiniteMahlo143.lean).
