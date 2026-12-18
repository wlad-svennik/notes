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

The two **term constants** are $J$ and $A$. Both can occur in function
position. We write application by juxtaposition, associating to the left,
so that $a b c=(a b)c$. The letters $a,b,c,f,g,x$ in the schemata stand
for terms. The machine instantiates them when it generates an axiom.
There is no separate substitution rule.

Every natural number can serve as a term code. The schemata restrict
which codes can occur in particular positions. We give the exact
[encoding](#why-the-same-machine-works) below.

A proposition has the form $s=t$. Even reflexivity requires a proof.
There is no built-in rule for replacing equals in arbitrary terms.

A sequent consists of a finite ordered list of premises and **one**
conclusion. We write $\Gamma\vdash Q$, or just $\vdash Q$ when the
list is empty. A proof of the latter establishes $Q$ outright.

Two sequents have special roles.

$$
\underbrace{\vdash J=J}_{\text{initial sequent}}
\qquad\qquad
\underbrace{\vdash J=A}_{\text{halting target}}
$$

Neither $J$ nor $A$ is a proposition. The language has no $\top$ or
$\bot$. The machine starts with one equation and searches for another.
The significance of finding it comes from the theorem relating this
search to NF.

## The equality tester and the separator

For a term $a$ of positive code, write $\delta_a$ for the equality
tester centred at $a$. The left operand selects the tester and the
right operand is its argument.

$$
a\mathbin{\overset{?}{=}}b := \delta_a\ b
$$

The equation $a=b$ is a **proposition**. The test
$a\mathbin{\overset{?}{=}}b$ is a **term**. We can apply it to $x$
to form $(a\mathbin{\overset{?}{=}}b)\ x$. The question mark adds no
propositional connective.

For $b$ of positive code, the **separator** $\sigma(a, b)$ supplies
an input common to $a$ and $b$.
If $a$ and $b$ are distinct functions in the NF interpretation,
$\sigma(a, b)$ is an input on which they disagree.

## The six sequent schemata

In addition to the initial sequent, take all instances of the six rows
below. The metavariables are local to each row. K, G, L, F and D require
$b$ to have positive code. X requires both $a$ and $c$ to have positive
code. All other parameters are unrestricted.

$$
\begin{aligned}
\mathrm K &\qquad & &\vdash J\ \delta_b\ x=b \\
\mathrm G & & &\vdash A\ f\ g\ b=f\ \delta_b\ (g\ b) \\
\mathrm L & & &\vdash
  \big(b\ \sigma(a, b)\mathbin{\overset{?}{=}}a\ \sigma(a, b)\big)(f\ a)
  =\big(b\mathbin{\overset{?}{=}}a\big)(f\ b) \\
\mathrm F & & f=g &\vdash f\ b=g\ b \\
\mathrm D & & a=b &\vdash (b\mathbin{\overset{?}{=}}a)\ x=x \\
\mathrm X & & a=b,\quad a=c &\vdash b=c
\end{aligned}
$$

K, G and L have no premises. F and D have one each. Only X has two.

The order in D is deliberate. The premise is $a=b$ and the machine
applies the tester centred at $b$ to $a$. Expanding the notation gives

$$
a=b\quad\vdash\quad (\delta_b\ a)\ x=x
$$

In particular, the restriction on $b$ ensures that the tester exists
even when $a$ is $J$.

## Interpreting the tester and separator in NF

### Choosing the identity as the default

In the application structure built from a model of NF, write $I$ for
the identity function and $K_t$ for the constant function with value
$t$. Thus $I x=x$ and $K_t x=t$. Schema K says that $J$ converts a
tester into a constant function. In the model this gives

$$
J\ \delta_t=K_t
$$

The construction lets us fix any element $n$ as the default. When
$a\ne b$, the tester returns $K_n$, so $(a\mathbin{\overset{?}{=}}b)\ x=n$
for every $x$. **Here we choose $n=I$.** The analogy with the Kronecker
delta is that $\delta_a$ singles out $a$. Its two values here are
functions.

$$
a\mathbin{\overset{?}{=}}b =
\begin{cases}
I   & \text{if } a=b \\
K_I & \text{if } a\ne b
\end{cases}
$$

To select between a then-branch $t$ and an else-branch $e$, supply
$K_t$ first and $e$ second.

$$
(a\mathbin{\overset{?}{=}}b)\ K_t\ e =
\begin{cases}
I\ K_t\ e=K_t\ e=t & \text{if } a=b \\
K_I\ K_t\ e=I\ e=e & \text{if } a\ne b
\end{cases}
$$

This explains why the first argument is $K_t$. Supplying $t$ directly
would give $t e$ on success.

The choice $n=I$ belongs to this interpretation. The calculus has no
symbol for $n$ and D specifies only the successful case. In the
[Lean archive](Pure_NF_130.zip), `CompactPure.oldAlgebra` in
`proof/PureNF.lean` takes $n$ as a parameter. The proof of
`CompactPure.upper` leaves its value arbitrary.

### Reading L in this model

The right side uses $\delta_b\ a$. The left side makes the same test
after applying both functions to the separator $\sigma(a, b)$.
Its tester is $\delta_{b\ \sigma(a, b)}$ and its argument is $a\ \sigma(a, b)$.
The separator depends only on $a$ and $b$, so the same input works
for every $f$.

$$
\vdash
\big(b\ \sigma(a, b)\mathbin{\overset{?}{=}}a\ \sigma(a, b)\big)(f\ a)
=\big(b\mathbin{\overset{?}{=}}a\big)(f\ b)
$$

If $a=b$, both tests return $I$. The two sides reduce to $f a$
and $f b$, which are equal.

If $a\ne b$, extensionality lets us choose $\sigma(a, b)$ externally
so that $a\ \sigma(a, b)\ne b\ \sigma(a, b)$. Both tests return $K_I$.
Applying $K_I$ to either $f a$ or $f b$ gives $I$.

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

We can derive $\vdash x=x$ for every term $x$ of positive code.
Put $t=J\ \delta_x\ J$. Applying K with argument $J$ gives
$\vdash t=x$. Since $t$ also has positive code, we may take $a=t$
and $b=c=x$ in X. The resulting proof is

$$
\frac{
  \vdash t=x
  \qquad
  \dfrac{\vdash t=x\qquad t=x,\quad t=x\vdash x=x}
        {t=x\vdash x=x}
}{\vdash x=x}
$$

Each pop removes one copy of $t=x$.
We use the same K instance twice. No step contracts two
premises into one. For $J$ we already have the initial sequent $\vdash J=J$.

For terms $x$ and $y$ of positive code, use $\vdash x=x$ to pop the first premise of
the X instance $x=x,\quad x=y\vdash x=y$. This gives the identity sequent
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

Write $\lvert t\rvert$ for the numerical code of a term $t$.
The [construction note](Pure_NF_130.pdf) uses two numerical operations.
Here we print them as $\mathsf I$ and $\mathsf E$ to distinguish the
pairing operation $\mathsf I$ from the identity function $I$.

$$
\begin{aligned}
\mathsf I(m,n)&=(m+n)(m+n+1)+2m\\
\mathsf E(m,n)&=\mathsf I(m,n)+1
\end{aligned}
$$

For the **term codes** below, put $m=\lvert a\rvert$ and
$n=\lvert b\rvert$. The tester $\delta_a$ and the test
$a\mathbin{\overset{?}{=}}b$ require $m>0$. The separator
$\sigma(a, b)$ requires $n>0$.

$$
\begin{aligned}
\lvert J\rvert &=0\\
\lvert A\rvert &=1\\
\lvert a b\rvert &=\mathsf I(m,n)\\
\lvert\delta_a\rvert &=\mathsf E(0,m)\\
\lvert a\mathbin{\overset{?}{=}}b\rvert &=\mathsf I(\mathsf E(0,m),n)\\
\lvert\sigma(a, b)\rvert &=\mathsf E(\mathsf I(m,n),\mathsf I(m,n))
\end{aligned}
$$

The order matters even in the simplest example. The test
$A\mathbin{\overset{?}{=}}J$ is $\delta_A\ J$ and has code
$\mathsf I(\mathsf E(0,1),0)=18$. Reversing the operands would
require $\delta_J$, but the machine reserves $\mathsf E(0,0)=1$
for $A$.

When $n>0$, we have $\mathsf I(m,n)>0$, so the code of
$\sigma(a, b)$ differs from every tester code.
Since $\mathsf I(0,0)=0$, $J J$ has the same code as $J$.

For a **proposition**, put $[s=t]=\mathsf I(\lvert s\rvert,\lvert t\rvert)$.
Encode a **sequent** by starting at its conclusion and adding premises
from right to left.

$$
\begin{aligned}
C(\vdash Q)&=[Q]\\
C(P,\Gamma\vdash Q)&=\mathsf E([P],C(\Gamma\vdash Q))
\end{aligned}
$$

For example, the code of an instance of X is

$$
\mathsf E([a=b],\mathsf E([a=c],[b=c]))
$$

The two occurrences of $\mathsf E$ record two entries in the premise
list. The original description reads this number as a right-associated
implication. The sequent reading requires no implication symbol at all.

### The reflexivity example in numbers

Take $x=A$ in the earlier proof. Then $t=J\ \delta_A\ J$.
The successive codes are

$$
\begin{aligned}
\lvert\delta_A\rvert &=\mathsf E(0,1)=3\\
\lvert J\ \delta_A\rvert &=\mathsf I(0,3)=12\\
\lvert t\rvert &=\mathsf I(12,0)=180
\end{aligned}
$$

Write $p=[t=A]=\mathsf I(180,1)=33302$ and
$q=[A=A]=\mathsf I(1,1)=8$. Both pops use the same proof of
$\vdash t=A$.

$$
\mathsf E(p,\mathsf E(p,q))\quad\longmapsto\quad
\mathsf E(p,q)\quad\longmapsto\quad q
$$

### Exact correspondence

**Proposition.** The set of numbers generated by
`Gate42.Generated` is precisely the set of codes of derivable sequents.

**Proof.** The initial sequent $\vdash J=J$ has code $\mathsf I(0,0)=0$.
Substituting the term codes into the six schemata gives the six
numerical rows with exactly the same restrictions. For example, L
uses the codes of $f$, $a$ and $b$ in that order as the arguments of `Gate42.rL`.
Writing $m=\lvert a\rvert$ and $n=\lvert b\rvert$ as above, the test
$b\mathbin{\overset{?}{=}}a$ on the right has code $\mathsf I(\mathsf E(0,n),m)$.
Both occurrences of $\sigma(a, b)$ have the same code.
A pop takes the codes $p$ and $\mathsf E(p,r)$ to $r$, exactly
as in the numerical detachment step. Induction on sequent proofs
now gives one inclusion.

Conversely, induct on numerical generation. The seed and rows have
already been accounted for. At detachment the induction hypothesis
gives a derivable sequent of code $\mathsf E(p,r)$. Since $\mathsf I$ and $\mathsf E$ are
injective pairings onto the even and odd numbers respectively, this
sequent has a first premise, uniquely coded by $p$, and the remaining
sequent has code $r$. In particular $p$ is even. The other induction
hypothesis gives a derivable sequent of code $p$, which must therefore
have empty antecedent and conclude that exact first premise.
We can now pop that premise to obtain the sequent of code $r$.

The halting target $\vdash J=A$ has code $\mathsf I(0,1)=2$.
The [Lean archive](Pure_NF_130.zip) defines the numerical system in
`proof/Gate42.lean`. The theorems
`PureMachine.table_checked` and `CompactPure.calibration` connect
generation of 2 to blank-tape halting and to a first-order refutation
of NF respectively. Combining those results with the correspondence
above gives

$$
\boxed{\text{The calculus derives }\vdash J=A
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
written with our turnstile and an infix relation $R$, illustrates
the distinction.

$$
\begin{aligned}
x\mathrel R y,\quad y\mathrel R z&\vdash x\mathrel R z\\
a\mathrel R b,\quad b\mathrel R c&\vdash a\mathrel R c
\end{aligned}
$$

Here the second line uses particular constants. Compare X with the
instance used in our numerical example. With $t=J\ \delta_A\ J$ we have

$$
t=A,\quad t=A\vdash A=A
$$

The machine enumerates such instances directly. The analogy concerns
the passage from schema to instance. Hertz's own system imposed further
restrictions on the use of variables and constants.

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
  gives the six rows in implication notation. The separator $\sigma(a, b)$ in L
  uses the revised 130-state encoding.
