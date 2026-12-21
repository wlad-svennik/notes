# First-order arithmetic in 140 states

R. Gutin

The machine halts from a blank tape exactly when first-order Peano arithmetic is inconsistent. This argument establishes the mathematical equivalence. The finite checks on the binary implementation and the simulation argument are described separately in [Bridge.md](../../engine/Bridge.md) and [Unary.md](../../engine/Unary.md).

The key feature of the arithmetic construction is a family of maps $T(d,-)$ with ranges $B_d$. For each $d$ and each definable map $f$ we can find an $e$ such that

$$
 T(e,v)=f(v)\quad(v\in B_d),\qquad T(e,d)=p
$$

for a distinguished point $p$ of the domain. The second equation contributes a new label when $f$ avoids $p$. In the other direction, every model of PA realizes these requirements by finite dictionaries inside the model, including when the model is nonstandard.

## 1. Sequents and POPWIP

An atom $x\sim y$ has code $I(x,y)$. In a sequent $\Gamma\vdash R$ the premises form an ordered list of atoms and the conclusion is a single atom. Write $P(x,y)=(x+y)(x+y+1)/2+y$, $I(x,y)=2P(y,x)$ and $E(x,y)=I(x,y)+1$. An empty premise list leaves the code of the conclusion unchanged. Prepending an atom of code $u$ to a sequent of code $v$ gives the code $E(u,v)$.

Use the initial sequent $\vdash 0\sim0$. The only inference rule is POPWIP (Pop Off a Premise When It's Proven).

$$
\frac{\vdash\varphi\qquad\varphi,\Gamma\vdash R}{\Gamma\vdash R}
$$

The [Lean proof](../../proof/POPWIP.lean) checks the equivalence with numerical generation. Even sequent codes have empty premise lists. Each odd code records the first premise and the remaining sequent.

For numerical names use

$$
\begin{aligned}
 fx&=I(x,f), & [x,y]&=E(x,y),\\
 Q(c)&=[0,c], & H(c)&=c\,0,\\
 T(x,y)&=0[x,y], & D(x,y,t)&=T([t,x],y).
\end{aligned}
$$

Application associates to the left. These eight axiom schemata use $a,b\geq0$, $c>0$, with the extra restriction $a>0$ in row 8.

$$
\begin{aligned}
(1)\quad &c\sim a,\quad b\sim a\vdash b\sim c,\\
(2)\quad &\vdash c(T(c,a))\sim T(Q(c),T(c,a)),\\
(3)\quad &\vdash D(b,c,ab)\sim D(b,c,ac),\\
(4)\quad &\vdash [cb,ab]\sim[c,a]b,\\
(5)\quad &b\sim c\vdash a\sim D(b,c,a),\\
(6)\quad &\vdash (ac)b\sim a(cb),\\
(7)\quad &\vdash cb\sim(cH(c))([a,cb]),\\
(8)\quad &b\sim c\vdash Q(c)a\sim[a,b].
\end{aligned}
$$

The target is $\vdash 0\sim1$, with code $2$. In the 133-symbol postfix program A, B, C, Z push $a,b,c,0$, a star forms $I$, and a plus increments the top. The exact order of the two arguments in $D$ matters for the zero cases below.

## 2. A point algebra when 2 is absent

Assume 2 is absent. Abbreviate provability of $\vdash x\sim y$ by $x\sim y$. Row 7 at $a=b=c=1$ gives an edge $r\sim s$ with positive endpoints. Applying row 1 with this edge twice gives $r\sim r$. Row 5 then gives $x\sim D(r,r,x)$, so row 1 with this edge twice gives reflexivity at every positive $x$. The initial 0 is reflexivity at zero. On positive names, comparing an edge with a reflexive edge gives symmetry. Row 1 then gives transitivity.

For $b\sim c$ with $c>0$, put $L=D(b,c,ab)$ and $M=D(b,c,ac)$. Rows 5 and 3 give $ab\sim L$, $ac\sim M$ and $L\sim M$. Both gates are positive. Using $M\sim L$ in row 1 gives $ab\sim M$. Using $ac\sim M$ gives $ab\sim ac$. This works even for $ab=0$ since $ac>0$.

On the quotient of positive names, each name $f$ thus acts by $F_f(p_x)=p_{fx}$ for $x>0$, where $p_x$ denotes the point of $x$. We call these maps represented. Their actions may depend on their names. Row 8 at $b=c$ gives the suffix map $F_{Q(c)}(t)=[t,p_c]$. This makes pairing respect the first coordinate on positive names. The same row with arbitrary $b\sim c$ makes pairing respect the second. For now, interpret all point equations using positive representatives. The operation $T$ is the action of name 0 on genuine pairs. Each suffix $g_x(t)=[t,x]$ is injective because $T([t,x],x)=t$ by row 5.

Rows 4 and 6 give pointwise pairing of maps with positive names and composition with positive inner name. For each positive name $c$ of $f$, let $h_c=F_{H(c)}$. By rows 7 and 6,

$$
 f(h_c([s,f(t)]))=f(t).
$$

Take $f$ to be an injective suffix. Then $t\mapsto h_c([f(t),f(t)])$ is the identity and has a positive name $i$ by pairing and composition.

Let $z=D(1,1,0)$. Row 5 gives $0\sim z$, with $z>0$. If $0\sim x$ for positive $x$, application gives $i0\sim ix\sim x$. Hence all such $x$ are equivalent, and raw 0 has the unambiguous point $p=p_z$. This differs from $q=p_1$, since $1\sim z$ and $0\sim z$ would give $0\sim1$ by row 1. Application to $0\sim z$ ensures that $p_{f0}=F_f(p)$ for every name $f$, including $f=0$ where $00=0$. Row 8 extends the usual interpretation of a pair to every positive first name and arbitrary second name. The raw $Q(c)=[0,c]$ remains a special name.

Each represented map now has a positive name by composing with identity. Taking $c=i$ in the displayed equation gives a second projection $U=h_i$, with $U([s,t])=t$. Composing $U$ with suffixes gives constants. The map $R(t)=T(t,U(t))$ gives a first projection, since $R([s,t])=s$. Thus pairing is injective. For any represented $f$ with positive name $c$, the map $r_f(v)=h_c([v,v])$ satisfies $f(r_f(f(t)))=f(t)$.

Rows 5 and 3 give $D(x,x,t)=t$ and $D(x,y,f(x))=D(x,y,f(y))$ for all represented $f$. For each positive name $c$, rows 2 and 5 also give

$$
 T(p_{Q(c)},T(p_c,y))=F_c(T(p_c,y)),\qquad T(p_{Q(c)},p_c)=p.
$$

For the second equation use $b=c$ and $a=0$ in row 5. The inner raw pair is precisely $Q(c)$ and the outer raw pair has positive first name. All the point equations pass through congruences respecting pairing and every represented unary map.

## 3. Definable functions

Take a maximal congruence separating $p,q$, which exists by unions of chains. Use the same notation in its quotient. Every nonidentity congruence there identifies $p,q$. For $x\ne y$ let $e(t)=D(x,y,t)$ and set

$$
 u\equiv v\quad\Longleftrightarrow\quad
 e(f(u))=e(f(v))\text{ for every represented }f.
$$

This is a congruence. Composition handles unary operations, and the two coordinates of pairing can be varied successively using represented maps that pair with a constant. We have $x\equiv y$ by row 3, so $p\equiv q$. In particular $D(x,y,p)=D(x,y,q)$.

Put $h(t)=D(p,q,t)$ and $k=h(p)=h(q)$. Apply the congruence for $p,q$ to $f(t)=D(t,q,p)$ to obtain $h(k)=h(p)=k$. Choose $m$ from $p,q$ different from $k$. The operation

$$
 N(x,y,t)=D(D(x,y,p),D(x,y,q),t)
$$

returns $t$ when $x\ne y$ and $h(t)$ when $x=y$. On the truth values $m,k$ the latter is constantly $k$. With $m$ as true, inequality is $N(x,y,m)$, negation is $N(P,m,m)$ and conjunction is $N(P,k,Q)$.

The point language has equality, pairing, the represented maps and point parameters. For a represented test $P(x,y)$ form

$$
 g(t)=[R(t),P(R(t),U(t))],\qquad w=r_g([x,m]).
$$

Then $g(w)=[x,m]$ tests whether some $y$ passes. Any witness puts $[x,m]$ in the range by taking $t=[x,y]$. Conversely a successful test gives the witness $U(w)$, even if $w$ is outside the range of pairing. Encoding tuples by pairs now gives all first-order tests by formula induction. Applying witness selection to graphs gives all definable total functions.

## 4. Prescribing a point and an action

Let $r=p_i$ for the positive identity name $i$. Suppose $p_c=F_c(r)$ for every positive $c$. Then $p_{Q(c)}=[r,p_c]$ by the suffix action. Fix $x$ and $t\ne r$, and put $d=[t,x]$. For a definable $f$ with $f(r)=d$ take a positive name $c$ of $f$. Row 2 at a representative of $x$ would give $f(t)=T([r,d],t)$ since $T(d,x)=t$. This is impossible because $f(t)$ can be prescribed independently of $f(r)$.

Thus some positive $j$ has $p_j\ne F_j(r)$. The name $[i,j]$ acts by the injection $t\mapsto[t,F_j(t)]$ and its point $[r,p_j]$ is outside that range. For any point $d$ and definable map $f$, postcompose by a definable map taking the exceptional point to $d$ and sending $[t,F_j(t)]$ to $f(t)$, with a default elsewhere. The resulting positive name $c$ has point $d$ by application and action $f$ by row 6.

## 5. Coding by labelled ranges

Put $B_d=\{T(d,b):b\text{ a point}\}$. For each $d,f$ just obtained take $e=p_{Q(c)}$. The equations at the end of Section 2 give

$$
 T(e,v)=f(v)\quad(v\in B_d),\qquad T(e,d)=p.
$$

In particular $B_e\supseteq\{p\}\cup f[B_d]$. Fix $u\ne U(p)$ and use the injection $J(t)=[t,u]$, whose range omits $p$. A pair of points $(d,h)$ codes the class

$$
 X_{d,h}=\{y:\exists t\in B_d\quad T(h,t)=J(y)\}.
$$

Membership and quantification over codes are first-order. A constant label $p$ on $B_d$ gives a code for the empty class. For a definable predicate $P$ prescribe a new map on $B_d$ retaining $T(h,t)$ precisely when that value equals $J(y)$ for some $y$ satisfying $P$, and returning $p$ otherwise. Use $p$ as default off $B_d$. The displayed equation gives a reader for this map. This codes the desired subset of $X_{d,h}$.

To adjoin $y$ use $f=J$ to obtain $e$ with $B_e\supseteq J[B_d]\cup\{p\}$. Prescribe the value $T(h,t)$ at $J(t)$ for $t\in B_d$, the value $J(y)$ at $p$ and $p$ elsewhere. The prescription is unambiguous by injectivity and omission of $p$. One more application of the equation realizes the map on $B_e$. The new class is exactly $X_{d,h}\cup\{y\}$. The construction requires no assumption about the external sizes of the ranges.

## 6. Interpreting PA

For a definable total map $F$, call $b$ reachable from $a$ if there is a coded $X$ containing both such that every coded $Y\subseteq X$ containing $a$ and closed under the $F$-edges within $X$ contains $b$. Closure here means that $x\in Y$ and $F(x)\in X$ imply $F(x)\in Y$. This is a point formula with the parameters of $F$.

A singleton gives reflexivity. Given a witnessing $X$ for $b$, adjoin $F(b)$ to $X$. The intersection of any competing subset with the old $X$ is coded by separation and contains $b$, so the competing subset contains $F(b)$. Thus the reachable class is closed under $F$. Conversely, for any definable class containing $a$ and closed under $F$, its intersection with $X$ is a coded competing subset, and therefore contains $b$. This proves induction on the reachable class for every definable predicate with parameters.

Take $p$ as zero and $S=J$ as successor. Let the numbers be the points reachable from $p$ under $S$. Successor is injective and omits zero. For a definable operation $g$ preserving the numbers and a starting number $a$, use reachability from $[p,a]$ under

$$
 [x,y]\longmapsto [S(x),g(y)]
$$

on pairs of numbers, with a fixed default elsewhere. Call the resulting class $L$. All its points are number pairs by induction. By closure and induction,

$$
 L=\{[p,a]\}\cup\{[S(x),g(y)]:[x,y]\in L\}.
$$

Indeed the right side is contained in $L$, contains the initial pair and is closed. There is exactly one second number over $p$. If there is exactly one over $x$, the equation and injectivity of $S$ give exactly one over $S(x)$. Induction proves totality and uniqueness. Starting at $a$ with $g=S$ gives $a+x$. Starting at zero with $g(y)=y+a$ gives $a\cdot x$. These definitions are uniform in $a$ and satisfy the recursion equations. Each arithmetic formula translates to a point formula, so induction holds for every instance in PA. Hence absence of 2 yields a model of PA.

## 7. Realization in any model of PA

Use the numbers of the model as points with $o=0$ and $q=1$. Reserve disjoint increasing tags for genuine pairs and tables $K(d,L)$ above these two atoms and all their fields and entries. For example, use nested tagged Cantor pairs for fields and for a finite list of dictionary entries, with the model's own notion of finiteness. Define a single PA-definable operation $T$ as follows.

* $T([t,x],b)$ is $t$ for $b=x$ and $o$ otherwise.
* $T(K(d,L),b)$ reads the dictionary with default $o$, except that it always returns $o$ at $b=d$.
* $T(o,b)=q$. All other first arguments give $o$.

For every positive first argument the result is strictly smaller than that argument. The exceptional value at $o$ therefore gives, for all $d,b$,

$$
 T(d,b)\ne d,\qquad T(d,b)\le\max(d,q).
$$

Assign a point $p_n$ and a PA-definable action $F_n$ to every standard numerical name $n$ by external induction.

* Put $p_0=o$, $F_0([x,y])=T(x,y)$ and $F_0=o$ off pairs. This gives $F_0(o)=o$ as required by $00=0$. Give 1 point $q$ and action $t\mapsto[t,o]$.
* For $n=fx>0$ set $p_n=F_f(p_x)$. For $x>0$ take $F_n=F_f\circ F_x$. At $x=0$ we have $n=H(f)$ with $f>0$. On a genuine pair $[s,v]$ take the least preimage of $v$ under $F_f$. On a table $K(d,L)$ take the least preimage of $d$. Use $o$ on failure or any other input.
* For a raw pair $[x,y]$ with $x>0$ use the genuine paired point and pointwise pairing of actions.
* For $c>0$ give $Q(c)$ the suffix action $t\mapsto[t,p_c]$ and point $K_c=K(p_c,L_c)$, with $L_c(v)=F_c(v)$ for $v\le\max(p_c,q)$.

All dependencies use smaller names. For the last clause, PA induction on the length of the dictionary supplies its code, using the defining formula for this specific $F_c$. This works even when $p_c$ is nonstandard.

Row 2 now holds because $T(p_c,p_a)$ lies in the dictionary domain and differs from the exceptional input $p_c$. Rows 4 and 6 hold by pairing and composition. In row 7, $cb>0$. For $a>0$ the second coordinate of $[a,cb]$ is $p_{cb}$. At $a=0$ the raw input is the table $K_{cb}$ carrying that same value. In both cases the inverse action selects a preimage of $F_c(p_b)$, giving the required equality after application of $c$.

For row 5 with positive payload name $a$, the inner pair $[a,b]$ is genuine and the gate returns $p_a$ when $p_b=p_c$. With $a=0$ and $b>0$ the inner raw pair is $Q(b)$, and $T(K_b,p_c)=o$ when $p_b=p_c$. With $a=b=0$ the inner raw pair is 1, giving $T(q,p_c)=o$. In row 3 the payload $ac$ is always a positive name. The payload $ab$ can be zero only when $a=b=0$, again giving $T(q,p_c)=o$. In this case the other gate returns $o$ if $p_c\ne o$, and if $p_c=o$ its payload is $F_0(o)=o$. For positive payload names both gates return equal values by the genuine pair rule. Row 8 uses the suffix action and its required positive first name $a$.

Interpret $x\sim y$ as $p_x=p_y$. A sequent holds if its conclusion is true whenever all its premises are true. POPWIP preserves this property. Row 1 is equality reasoning, and the other rows are true by the checks above. The initial sequent holds. The target $\vdash 0\sim1$ asserts $o=q$, which is false. Thus consistency of PA implies absence of 2 by first-order completeness. Together with Section 6 this proves the claimed equivalence.
