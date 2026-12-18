# The 130-state NF machine as a calculus of atomic sequents

R. Gutin · 18 December 2026

**There are no propositional connectives and no propositional constants in this calculus.**
Every proposition is an equation. The calculus has no quantifiers either.
Its only inference rule is **Pop Off a Premise When It's Proven** (POPWIP).

Consider the axiom schema X.

$$
a=b,\quad a=c\ \vdash\ b=c
$$

There are three equations here. The comma separates the two premises.
The turnstile separates the premises from the conclusion. Neither symbol
forms a new proposition. We can therefore write $P,Q\vdash R$, but
$P\vdash(Q\vdash R)$ is ill-formed. Only a proposition can be the
conclusion, and a sequent is a different kind of expression.

This reading gives exactly the proof search performed by the
[130-state machine](README.md) for Quine's New Foundations (NF).
It leaves every transition unchanged. The restriction to equations applies
to the machine's calculus. NF itself is expressed in first-order logic.

## Propositions and sequents

Write application by juxtaposition, associating to the left, so that
$abc=(ab)c$. Every natural number can serve as a term code. The letters
$a,b,c$ are metavariables for these codes. The machine instantiates
them when it generates an axiom. There is no separate substitution rule.

A proposition has the form $s=t$. We use the equality sign for the
single binary relation the machine generates. For example, reflexivity
requires a proof. There is no built-in rule for replacing equals in
arbitrary terms.

A sequent consists of a finite ordered list of propositions and one
conclusion. We write $\Gamma\vdash Q$, or just $\vdash Q$ when the list
is empty. A proof of the latter establishes $Q$ outright.

Two sequents have special roles.

$$
\underbrace{\vdash 0=0}_{\text{initial sequent}}
\qquad\qquad
\underbrace{\vdash 0=1}_{\text{halting target}}
$$

The symbols $0$ and $1$ are **term constants**. They can occur in
function position, as in K and G below. Neither is a proposition.
The language has no $\top$ or $\bot$. The machine starts with a
particular equation and searches for another. The significance of
finding it comes from the theorem relating this search to NF.

## The six sequent schemata

In addition to the initial sequent, take all the following instances.
In every row $c>0$. In X also require $a>0$. All other parameters may
be zero. These tests concern the numerical codes only.

$$
\begin{aligned}
\mathrm K &\qquad & &\vdash 0\,H(c)\,a=c \\
\mathrm G & & &\vdash 1\,b\,a\,c=b\,H(c)\,(a\,c) \\
\mathrm L & & &\vdash H(c\,w)\,(b\,w)\,(a\,b)=H(c)\,b\,(a\,c) \\
\mathrm F & & a=b &\vdash a\,c=b\,c \\
\mathrm D & & b=c &\vdash H(c)\,b\,a=a \\
\mathrm X & & a=b,\ a=c &\vdash b=c
\end{aligned}
$$

Here $H(c)$ is a term and $w=w(b,c)$ is the witness term used in L.
Their exact codes are given below. K, G and L have no premises. F
and D have one each. Only X has two.

## The equality tester

For a positive term code $b$, write $\tau_b=H(b)$ and abbreviate
application of this tester by

$$
a\mathbin{\overset{?}{=}}b := \tau_b\,a.
$$

The distinction is visible in D, with the variables renamed.

$$
a=b \ \vdash\ (a\mathbin{\overset{?}{=}}b)\,x=x
$$

On the left, $a=b$ is a proposition. On the right,
$a\mathbin{\overset{?}{=}}b$ is a **term** that can be applied to $x$.
The question mark adds no propositional connective.

### Choosing the identity as the default

Now interpret the terms in the application structure built from a model
of NF. Write $I$ for the identity function in this section, and $K_t$
for the constant function with value $t$. Thus $I\,x=x$ and $K_t\,x=t$.
Schema K supplies $K_t$ as $0\,H(t)$ for positive term codes $t$.

The construction lets us fix any element $n$ as the default. When
$a\ne b$, the tester returns $K_n$, so $(a\mathbin{\overset{?}{=}}b)\,x=n$
for every $x$. **Here we choose $n=I$.** The tester therefore satisfies

$$
a\mathbin{\overset{?}{=}}b =
\begin{cases}
I   & \text{if } a=b,\\
K_I & \text{if } a\ne b.
\end{cases}
$$

To select between a then-branch $t$ and an else-branch $e$, supply
$K_t$ first and $e$ second.

$$
(a\mathbin{\overset{?}{=}}b)\,K_t\,e =
\begin{cases}
I\,K_t\,e=K_t\,e=t & \text{if } a=b,\\
K_I\,K_t\,e=I\,e=e & \text{if } a\ne b.
\end{cases}
$$

This explains why the first argument is $K_t$. Supplying $t$ directly
would give $t\,e$ on success.

The choice $n=I$ belongs to this interpretation. The calculus has no
symbol for $n$ and D specifies only the successful case. In the
[Lean archive](Pure_NF_130.zip), `CompactPure.oldAlgebra` in
`proof/PureNF.lean` takes $n$ as a parameter. The proof of
`CompactPure.upper` leaves its value arbitrary.

### Reading L in this model

Rename the functions being compared to $a,b$ and write
$\delta(a,b)=w(a,b)$ for their witness. The same witness is used
for every $f$. With the restriction $b>0$ on the code, L reads

$$
\vdash
\big(a\,\delta(a,b)\mathbin{\overset{?}{=}}b\,\delta(a,b)\big)(f\,a)
= \big(a\mathbin{\overset{?}{=}}b\big)(f\,b).
$$

If $a=b$, both tests succeed and the two sides give $f\,a=f\,b$.
If $a\ne b$, extensionality lets us choose $\delta(a,b)$ externally
so that $a\,\delta(a,b)\ne b\,\delta(a,b)$. Both tests then fail.
Each side has supplied just one argument to $K_I$, so both sides
give $I$.

## Pop Off a Premise When It's Proven

Once we have proved $P$ unconditionally ($\vdash P$), we may **pop** it
from any sequent in which it is the **first premise**.

$$
\frac{\vdash P\qquad P,\Gamma\vdash Q}{\Gamma\vdash Q}
\qquad\text{(POPWIP)}
$$

Each pop removes one occurrence of $P$ and leaves the remaining
premises in order. As no step adds a premise, every sequent in a
derivation has at most two premises.

### An example with two identical premises

We can derive $\vdash x=x$ for every positive code $x$.
Put $t=0\,H(x)\,0$. K gives $\vdash t=x$. Since $t$ is positive,
we may take $a=t$ and $b=c=x$ in X. The resulting proof is

$$
\frac{
  \vdash t=x
  \qquad
  \dfrac{\vdash t=x\qquad t=x,\ t=x\vdash x=x}
        {t=x\vdash x=x}
}{\vdash x=x}.
$$

Each pop removes one copy of $t=x$.
We use the same K instance twice. No step contracts two
premises into one. At code zero reflexivity is already the initial sequent.

For positive $x,y$, use $\vdash x=x$ to pop the first premise of
the X instance $x=x,\ x=y\vdash x=y$. This gives the identity sequent
$x=y\vdash x=y$.
Reflexivity of the relation and identity for a sequent are different
statements.

### Why weakening, exchange and contraction are unnecessary

**Proposition.** Adding weakening, exchange and contraction preserves
exactly the derivable sequents with empty antecedent.

**Proof.** For every sequent $\Gamma\vdash Q$ in an extended proof,
suppose we have original proofs of every entry of $\Gamma$ with empty
antecedent. We claim we can produce an original proof of $\vdash Q$.

Proceed by induction on the extended proof. At an axiom, use the
supplied proofs to pop the premises from left to right. If the last
step is a pop, the first induction hypothesis supplies a proof of the
missing first premise.
Prepend it to the list of supplied proofs and apply the second
induction hypothesis. At weakening discard the extra supplied proof,
at exchange reorder the supplied proofs, and at contraction use one
supplied proof twice. This proves the claim. For empty $\Gamma$ there
is nothing to supply. The converse holds because all original proofs
remain available.

The qualification about the empty antecedent matters. Weakening alone
could produce sequents with three premises, which the original calculus
can never generate.

## Why the same machine works

Use the two numerical operations from the [construction note](Pure_NF_130.pdf).

$$
I(x,y)=(x+y)(x+y+1)+2x,\qquad E(x,y)=I(x,y)+1.
$$

In **term position** the codes are

$$
a\,b=I(a,b),\qquad H(c)=E(0,c),\qquad w(b,c)=E(I(b,c),I(b,c)).
$$

These are conventions for reading numbers. In particular $I(0,0)=0$,
so applying $0$ to itself already gives code $0$. The restriction
$c>0$ keeps $H(c)$ distinct from the reserved code $E(0,0)=1$ and
makes the first component of the witness code positive.

In **proposition position** write $[s=t]=I(s,t)$. Encode a sequent
by starting at its conclusion and adding the premises from right to left.

$$
\begin{aligned}
C(\vdash Q)&=[Q],\\
C(P,\Gamma\vdash Q)&=E([P],C(\Gamma\vdash Q)).
\end{aligned}
$$

Thus X has code $E(I(a,b),E(I(a,c),I(b,c)))$. The two occurrences
of $E$ record two entries in a list. The original description reads
this number as a right-associated implication. The sequent reading
requires no implication symbol at all.

For example, take $x=1$ in the proof of reflexivity. Then $H(1)=3$,
$0\,H(1)$ has code $12$ and $t$ has code $180$. Write
$p=I(180,1)=33302$ and $q=I(1,1)=8$. Both pops use the same proof
of the equation with code $p$.

$$
E(p,E(p,q))\quad\longmapsto\quad E(p,q)\quad\longmapsto\quad q
$$

**Exact correspondence.** The set of numbers generated by
`Gate42.Generated` is precisely the set of codes of derivable sequents.

**Proof.** Code $0=I(0,0)$ represents the initial sequent. Substituting
the definitions into the six schemata gives the six numerical rows
with the same restrictions. A pop takes the codes $p$
and $E(p,r)$ to $r$, exactly the numerical detachment step. This proves
one inclusion by induction on sequent proofs.

Conversely, induct on numerical generation. The seed and rows have
already been accounted for. At detachment the induction hypothesis
gives a derivable sequent of code $E(p,r)$. Since $I$ and $E$ are
injective pairings onto the even and odd numbers respectively, this
sequent has a first premise, uniquely coded by $p$, and the remaining
sequent has code $r$. In particular $p$ is even. The other induction
hypothesis gives a derivable sequent of code $p$, which must therefore
have empty antecedent and conclude that exact first premise.
We can now pop that premise to obtain the sequent of code $r$.

In particular $C(\vdash 0=1)=I(0,1)=2$. The [Lean archive](Pure_NF_130.zip)
defines the numerical system in `proof/Gate42.lean`. The theorems
`PureMachine.table_checked` and `CompactPure.calibration` connect
generation of 2 to blank-tape halting and to a first-order refutation
of NF respectively. Combining those results with the correspondence
above gives

$$
\boxed{\text{The calculus derives }\vdash 0=1
\quad\Longleftrightarrow\quad
\text{NF proves a contradiction.}}
$$

The equivalence in this display belongs to the metatheory.
The [Lean replay](../nf-efa-bounds-20261214/formal/reports/nf130-full-theory-build.log)
covers the machine and the numerical calculus. The sequent correspondence
and structural-rule argument above are proofs on paper.

## Paul Hertz and the 1920s

Paul Hertz studied systems of sentences (*Satzsysteme*) in a series of
papers beginning in [1922](https://doi.org/10.1007/BF01459067) and
[1923](https://doi.org/10.1007/BF01448090). His starting point was a
collection of atomic premises with a single atomic conclusion. One
could study how such sentences compose before introducing any rules
for logical connectives.

In [1929](https://doi.org/10.1007/BF01454856) Hertz distinguished
*Makrosätze*, containing variables, from *Mikrosätze*, containing
constants. An example from the historical account by
[Schroeder-Heister, §6](https://doi.org/10.2178/bsl/1182353872),
written with our turnstile, illustrates the distinction.

$$
\begin{aligned}
R(x,y),\ R(y,z)&\vdash R(x,z)\\
R(a,b),\ R(b,c)&\vdash R(a,c)
\end{aligned}
$$

Here the second line uses particular constants. Compare X with the
instance $180=1,\ 180=1\vdash 1=1$ from the example above, where the
numerals stand for term codes. The machine enumerates such instances
directly. The analogy concerns the passage from schema to instance.
Hertz's own system imposed further restrictions on the use of
variables and constants.

The systems differ in how they compose sequents. Hertz treated the
antecedent as a set. His *Syllogismus* could discharge several premises
at once and carry assumptions forward. His *unmittelbarer Schluss*
allowed weakening. Our antecedent is an ordered list, and the machine
discharges only its first entry with an unconditional proof. In modern
automated deduction this is a form of **positive unit resolution** on
ground definite Horn clauses, with the first premise selected. Each
equation is treated as an atom.

## Further reading

- Paul Hertz, *Über Axiomensysteme für beliebige Satzsysteme*,
  *Mathematische Annalen* **87** (1922), 246–269, **89** (1923), 76–102,
  and **101** (1929), 457–514. The links above point to the three papers.
- Peter Schroeder-Heister, [*Resolution and the Origins of Structural Reasoning*](https://doi.org/10.2178/bsl/1182353872),
  *Bulletin of Symbolic Logic* **8** (2002), 246–265. Sections 3 and 6
  describe Hertz's rules and his treatment of variables.
- Samuel R. Buss, [*An Introduction to Proof Theory*](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/handbookI/ChapterI.pdf#page=25),
  §1.3.5, on resolution for Horn clauses.
- The [earlier numerical calculus](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/nf132-20261210/predecessor/transfer.md#arithmetic-formulas-and-terms)
  gives the six rows in implication notation. The witness in L here
  uses the revised 130-state encoding.
