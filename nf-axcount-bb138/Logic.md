# The seven rows of the 138-state machine

R. Gutin

The logical program has 130 letters. Its first row does two jobs. At equal inputs it enforces $(Fb)b=b$. At arbitrary inputs it gives the tester law needed for NF. The last row enforces $F(Fb)c=Fb$. Together these suffice for full Counting.

This is a mathematical reduction to the existing variable-witness NF argument in `Witness131` and the Counting construction in the 141-state proof. It concerns the decoded word. The separate argument connecting the machine to generation of code 2 is outlined in the README. The adapted sources for the variable-witness construction are included under `proof/`.

```text
ZC*+B*AZ+B*B***ZCZC*+B*A*+**+BZC*+B*A*+**AC***
AB*AC*BC***+
ZZC*+*A*C*
BC*ZC*+B*A*A**+
Z++B*A*C*BZC*+*AC***
AB*AC*BC**+*+
Z+Z+B**C*Z+B**
```

## Reading the word

Put $I(x,y)=(x+y)(x+y+1)+2x$ and $E(x,y)=I(x,y)+1$. The stack letters `*` and `+` apply $I$ and successor. In terms, write $xy=I(x,y)$, associating to the left. In formulas, $I(x,y)$ asserts equality and $E$ forms an implication. Start with 0, add the retained row instances, and close under detachment. Write $x\sim y$ if $I(x,y)$ is generated.

Set $J=0$, $F=1$, $G=JF=2$, $H_c=E(0,c)$, $T(c,b)=H_c b$, $P(b)=(Fb)b$ and $w=E(T(c,b),a)$. Each batch has $a,b\ge0$ and $c>0$.

| Row | Length | Assertion |
|---|---:|---|
| L | 46 | $T(c,b)(aP(b))\sim T(cw,bw)(ac)$ |
| F | 12 | $a\sim b\Rightarrow ac\sim bc$ |
| K | 10 | $JH_c a\sim c$ |
| D | 15 | $b\sim c\Rightarrow T(c,b)a\sim a$ |
| G | 20 | $Gbac\sim bH_c(ac)$ |
| X | 13 | $a\sim b\Rightarrow(a\sim c\Rightarrow b\sim c)$ |
| Step | 14 | $F(Fb)c\sim Fb$ |

Only Step is discarded at $a=0$. Its code $s=I(I(F(Fb),c),Fb)$ is at least $c$, so $E(s,b)>c$ as required by the drop test. Taking $a=1$ supplies every Step instance since it ignores $a$.

## From nonderivability of 2 to consistency

Assume $0\not\sim1$. On positive terms $\sim$ is an equivalence relation. K and X first give $1\sim1$ by using the same K instance twice. D at $b=c=1$ gives $T(1,1)x\sim x$, so X gives $x\sim x$ for every positive $x$. X then gives symmetry and transitivity. Row F permits application to a common positive argument.

Here is the additional argument needed for L. Take $a,b,c>0$ with $b\sim c$. The witness $w$ is positive. Row F gives $bw\sim cw$, so D removes **both** testers in L, giving

$$
aP(b)\sim ac.
$$

Taking $c=b$ separately gives $aP(b)\sim ab$. The two witnesses may differ, since neither remains after D. Transitivity now gives $ab\sim ac$. This proves argument congruence without assuming it in advance. Setting $a=T(1,1)$ in the diagonal instance and using D gives $P(b)\sim b$.

For arbitrary positive $a,b,c$, use the new congruence under $T(c,b)$ to replace $aP(b)$ by $ab$. This recovers precisely the variable-witness row of `Witness131/proof/Weak143.lean`,

$$
T(c,b)(ab)\sim T(cw,bw)(ac),\qquad w=E(T(c,b),a).
$$

The generator in that proof is now the positive term $JF$ instead of code 1. The combinator derivations use its action in G, which is unchanged. A positive representative $j=T(1,1)0$ satisfies $j\sim0$ by D and $0\sim j$ by X. Thus $j\not\sim1$ by X. Row F gives $ju\sim Ju$ for positive $u$, so the selector can be used with positive representatives. These are the generator and separation arguments of the 141-state `Weak143.lean`.

We can therefore apply the variable-witness construction of `Witness131` (`Weak143.lean`, `Rising.lean`, `RisingQuot.lean`) and the same saturation as in `AxLower.lean`. In particular this construction allows a separate witness for each context $a$. Its extensionality argument assumes equality of the two functions at **every** argument. Applied to a pair of constants $Kx,Ky$, every witness gives the same two values $x,y$. This is why the context dependence causes no extra hypothesis in the saturation proof.

More precisely, the initial proper congruence separates $e$ from $Ke$ by `Rising.distinct`. Enumerate the pairs of positive representatives and extend the current congruence for each next pair by `Rising.finite` on that singleton. Each step preserves this separation and the prior relation. In the union, any two congruence premises hold together at the larger of their two stages. The original laws, including each witness, persist by inclusion. Every pair has now been split. See `Chain145.lean` for this construction.

The resulting nontrivial extensional quotient has positive representatives. Both derived equations survive extension of the congruence and passage to this quotient, so for all $x,y$,

$$
(Fx)x=x,\qquad F(Fx)y=Fx.
$$

Let $D=\operatorname{ran}F$ and let $e$ denote the identity. On $D$ we have $Fd=Kd$, so $F$ is injective there. To see that its restriction misses an element, split into two cases.

* If $e\in D$, then $e\notin F[D]$ because the identity is not constant in a nontrivial quotient.
* If $e\notin D$, then $Fe\in D$. An equality $Fd=Fe$ with $d\in D$ would give $d=(Fd)e=(Fe)e=e$, a contradiction. Thus $Fe\notin F[D]$.

For fixed $p=e$ we have $F(Fx)p=Fx$ and the gap just proved. These are exactly the premises of `CompactAx.of_cancel` in `CountingReadback.lean`. The internal graph $d\mapsto\{(Fd)p\}$ on $D$ is the singleton map, so $D$ is strongly Cantorian as well as Dedekind-infinite. The existing readback obtains Counting on all internal natural numbers and consistency of pure NF with Counting.

## From a model of NF with Counting to nonderivability of 2

Use the 141-state construction in `SwapKit.lean`, `RowRelabel.lean` and `KPure.lean`. In the original chart write $p$ for the involution and $f$ for the counting function. In the relabelled chart $F=p(f)$, the constant label is $K'x=p(Kx)$, the identity is unchanged and $Fx=f(x)$. The graph defining $f$ gives two possibilities at each $x$.

* If it follows a jump $x\to y$, the exchange defining $p$ gives $y=p(Kx)=K'x$.
* Otherwise $f(x)=e$.

Consequently $(Fx)x=x$ in both cases. The existing advance law gives $F(Fx)y=Fx$. The patched selector still satisfies $JJ=J$, $JF=G$, $JH_c=K'c$ on tester rows, and $J\ne F$.

For clarity, the witness is interpreted by the term recoding $R$ of `Witness131/proof/Gate42.lean`. It fixes zero, commutes with $I$, sends $E(0,y)$ to $E(0,Ry)$, and for $x>0$ sends $E(x,y)$ to

$$
E(\operatorname{snd}(\operatorname{fst}(Rx)),\operatorname{snd}(Rx)).
$$

Here the projections undo $I$ or $E$ according to parity. Recursion on smaller codes shows that positive codes remain positive. In particular $R1=1$ and $R(E(T(c,b),a))=E(Rc,Rb)$. Thus the recoded witness has exactly the original tester semantics. This recoding acts on the two **terms** of each atomic formula. Implications are interpreted recursively as in `Formula.lean`.

Since $P(b)=b$ in this model even when $b=0$, L reduces to the ordinary tester law with that witness. Rows F, K, D, G and X are the existing valid rows, and Step holds by advance. All implication consequents exceed 1 by positivity of $c$ or of the tester tag. Zero is true and detachment preserves truth. Code $2=I(0,1)$ would assert $J=F$, which is false. Hence 2 is not generated.

By first-order completeness, nonderivability of 2 is equivalent to consistency of NF with AxCount. Equivalently the search for a derivation of 2 succeeds precisely if NF with AxCount is inconsistent.
