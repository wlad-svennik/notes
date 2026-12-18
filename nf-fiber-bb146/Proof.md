# Why the fiber rule gives exactly the consistency test for NF+CS

R. Gutin · 18 December 2026

Let $TX$ be the set of singletons of members of $X$. Write “strong” when the graph of $x\mapsto\{x\}$ on $X$ is a set. All injections and surjections below are represented by sets in the relevant model. The two auxiliary principles are

$$
\begin{aligned}
(\mathrm I) &\quad X\hookrightarrow TX \implies X\text{ is strong},\\
(\mathrm S) &\quad TX\twoheadrightarrow X \implies X\text{ is strong}.
\end{aligned}
$$

The ordinary CS axiom assumes a bijection $X\simeq TX$. We need two quite different uses of (I). First we extract it in a model of FunctionNF from a nonhalting computation. In the other direction we construct a new NF model satisfying (I) from consistency of NF+CS. The argument leaves open whether CS implies (I) in the original model.

## From nonhalting to consistency of NF+CS

The [machine proof](proof/Numerical.lean) converts nonhalting into the absence of a derivation of code 2. The [term quotient](proof/FiberModel.lean) then gives application and the operations in the [seven-rule logic](proof/FiberLogic.lean). Write $Kx$ for the constant function with value $x$. We have $J(Hx)=Kx$.

For each $s$, the last rule makes **one** of the fibers

$$
D_d=\{z\in\operatorname{ran}(s):s(H(s(zJ)))=d\},\qquad d\in\operatorname{ran}(s)
$$

strong. This is [selector_strong](proof/StrongFiber.lean). We cannot prescribe $d$. The key is to choose $s$ so that **every** such fiber contains an internal copy of $T^4X$.

### A free first row

Fix $X$ with $X\hookrightarrow TX$. Let $N$ be the Frege natural numbers and put $Y=\mathcal P(N\times X)$ using Kuratowski pairs. For $a\in Y$, let $a_n$ denote its row at $n$, a subset of $X$. Define

$$
\operatorname{push}(x,a)_0=\{x\},\qquad
\operatorname{push}(x,a)_{n+1}=a_n,\qquad
\operatorname{tail}(z)_n=z_{n+1}.
$$

For example, if $a$ has first two rows $\{u\},\{v\}$, the first three rows of $\operatorname{push}(x,a)$ are $\{x\},\{u\},\{v\}$. Deleting the first row recovers $a$, and the first row alone recovers $x$. The [formal proof](proof/GridTail.lean) uses an injective successor missing zero.

[The index lemma](proof/IndexLift.lean) proves $N\hookrightarrow TN$. On Frege cardinals use the relation $n\mapsto\{m\}$ when $n$ is the cardinal of the singleton image of a set of cardinal $m$. Induction shows existence and uniqueness of this preimage. It does not assume AxCount. [Products and powersets](proof/IndexSpace.lean) now give an internal injection $i:Y\hookrightarrow TY$.

### Making the test delete one row

When $i(t)=\{b\}$, set $s(t)=Kb$. For $t\notin Y$, the selector extracts $((Jt)J)J$, takes its singleton and tries to invert $i$ and delete the first row. It returns the constant function with that decoded value, defaulting to $K\varnothing$ if decoding fails. See [DecodeShift](proof/DecodeShift.lean) and [ShiftSelector](proof/ShiftSelector.lean).

The two branches work together because $H(Kb)\notin Y$. Otherwise $Kb$ would be a Kuratowski pair since $H(Kb)$ accepts $Kb$. A pair is nonempty and omits the empty set, so it cannot be a constant function. Consequently, for $z\in Y$ with $i(z)=\{b\}$ and tail $a$,

$$
s(H(s((Kz)J)))=s(H(s(z)))=s(H(Kb))=Ka.
$$

Take any $d$ in the range of $s$. It has the form $Ka$ for $a\in Y$. Given $x\in X$, set $z=\operatorname{push}(x,a)$. Then $Kz$ passes this test. It also belongs to the range of $s$, by applying the same decoding argument to $\operatorname{push}(x,z)$. This extra range check is essential.

[AllCovered](proof/AllCovered.lean) constructs the internal injection

$$
T^4 X\hookrightarrow D_d,\qquad
\{\{\{\{x\}\}\}\}\longmapsto K(\operatorname{push}(x,a)).
$$

The four singletons balance the types of the pair, the set of pairs and the constant function. [Descent](proof/FiberCover.lean) transfers strength to $X$. This proves (I) in the interpreted structure. Every bijection is an injection, so the existing FunctionNF readback yields [consistency of NF+CS](proof/NFCSLower146.lean).

## From consistency of NF+CS to nonhalting

[InjectionTower146](proof/InjectionTower146.lean) starts with consistency of NFU+Infinity+CS, obtained by the existing interpretation of that theory in NF+CS. Completeness gives a model. The adapted tower construction works inside its host, including for nonstandard indices.

### Matching labels without surjectivity

In the original construction the three flags for a proposed graph $f$ record totality, surjectivity, and the requirement that two relevant edges have equal inputs exactly when they have equal outputs. The [changed clauses](tower/CantorClauses.lean) require the first and third flags to produce the singleton graph. All code bounds, including the one for flag 2, are retained.

In adjacent levels take two member fields $Y,Y'$ and canonical enumerations $e:J\simeq Y$ and $e':J'\simeq Y'$. [The selection condition](tower/HostTerm.lean) uses separate index sets and matches common labels. It asks for the graph consisting of the pairs

$$
\langle e(j),\{e'(j)\}\rangle\qquad(j\in J\cap J').
$$

The support argument applies on the actual edges of this partial matching. The remaining issue is whether the labels of the terms we need survive.

[The tower proof](tower/TowerCantor.lean) constructs an injection from the higher field into the lower field and conjugates it by the enumerations. The theorem `idx_embed_chain` composes the induced injections along the sequence by internal induction. The result embeds $J$ into a lower index set $J_p$, which in turn embeds into the ladder set $L'$.

Let $U\subseteq L'$ be the image of the composite. Since $U\simeq J\simeq Y$, the minimality of the canonical index set $J$ places it at or before $U$ in the host well-order. Thus any bound for $L'$ contains every original label $j\in J$. This is `bound_embeds`. No inclusion $J\subseteq J_p$ is needed. [Homogeneity](tower/TowerCantorSound.lean) transfers the same label one level down, which suffices for [the three graph clauses](tower/HostCantor.lean).

The proof passes through the [formula encoding](tower/CutFmlK.lean) and [terms on the cut](tower/CutTermK.lean). In [the quotient](tower/TermAlgK.lean) a proposed injection forces flags 1 and 3 by their counterexample terms. The three graph clauses now make its domain strong. This supplies an NF model of (I).

### Inverse images finish the argument

Given a surjection $r:TD\to D$, map $U\subseteq D$ to

$$
\bigl\{\{a\in D:r(\{a\})\in U\}\bigr\}.
$$

This is an internal injection $\mathcal P(D)\hookrightarrow T\mathcal P(D)$. Surjectivity distinguishes different subsets, with no choice of representatives. By (I), the powerset has a singleton graph. To recover the graph on $D$, test $a\in D$ and whether the powerset graph pairs $\{a\}$ with $\{z\}$. This holds exactly when $z=\{a\}$. [Preimage146](proof/Preimage146.lean) verifies these comprehensions and proves (S). The [construction from (S)](proof/FromSurjection.lean) gives a model of the fiber logic, hence nonhalting.

### The converse within one NF model

The separate [OneSided146 proof](OneSided146.lean) verifies (S) $\Rightarrow$ (I). Given an injection $X\to TX$ with $X$ nonempty, fix $d\in X$. Invert its graph on the image and use $d$ on the rest of $TX$. This gives a surjection $TX\to X$. If $X$ is empty, it is already its own singleton graph. Thus (S) and (I) are equivalent in each NF model. This step is independent of the construction of a new model from consistency of NF+CS.

## Final statements

[Verified146](proof/Verified146.lean) combines the two directions. [FiniteMahlo146](proof/FiniteMahlo146.lean) applies the formal NF+CS equiconsistency theorem and [finite proof support](proof/FiniteLevels146.lean). The quantifier is important. Halting is equivalent to a refutation at **some** finite Mahlo level. Nonhalting is equivalent to consistency at **every** finite level. These equivalences do not decide whether the machine halts.

