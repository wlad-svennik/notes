# Second-order arithmetic in 141 states

R. Gutin

The calculus below generates 2 exactly when $Z_2$ is inconsistent. Here $Z_2$ is two-sorted second-order arithmetic with induction and full impredicative comprehension with parameters, in the ordinary first-order proof system for the two sorts. The argument uses Henkin models. It does not assume the number domain is standard.

The new first row uses a table that acts as a prescribed map on its own range. For every represented map $f$ there is a point $d$ with

$$
 T(d,T(d,y))=f(T(d,y)) \quad\text{for every point }y.\tag{*}
$$

Two readings give a nonempty class closed under $f$. The class need not contain a prescribed starting point. Section 4 recovers that extra property by iterating an operation that extends paths.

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
 fx&=I(x,f), & [x,y]&=E(y,x),\\
 Q(c)&=[0,c], & H(c)&=c\,0,\\
 T(x,y)&=0[x,y], & D(x,y,t)&=T([x,t],y).
\end{aligned}
$$

Application associates to the left. These eight axiom schemata use $a,b\geq0$, $c>0$, with the extra restriction $a>0$ in row 8.

$$
\begin{aligned}
(1)\quad &\vdash T(Q(a),T(Q(a),c))\sim a(T(Q(a),c)),\\
(2)\quad &\vdash D(c,b,ac)\sim D(c,b,ab),\\
(3)\quad &\vdash [cb,ab]\sim [c,a]b,\\
(4)\quad &\vdash (ac)b\sim a(cb),\\
(5)\quad &\vdash cb\sim(c H(c))([cb,a]),\\
(6)\quad &b\sim c\vdash a\sim D(c,b,a),\\
(7)\quad &c\sim a,\quad b\sim a\vdash b\sim c,\\
(8)\quad &c\sim a\vdash Q(a)b\sim[c,b].
\end{aligned}
$$

The target is $\vdash 0\sim1$, with code $2$. In the postfix program, A, B, C, Z push $a,b,c,0$, the star forms $I$ and the plus increments the top. The identical subexpression $T(Q(a),c)$ occurs twice in row 1. Reusing its decoder saved one state relative to the two-argument coding equation in the 143-state version. A further change to the decoder wiring saved another state without altering any row. The preimage and projection are combined in row 5.

## 2. Obtaining a point structure when 2 is absent

Abbreviate provability of $\vdash x\sim y$ by $x\sim y$. Row 5 has an instance $r\sim s$ with both endpoints positive, for example by setting all three variables to 1. Using the same premise in both positions in row 7 gives $r\sim r$. Row 6 now gives $x\sim D(r,r,x)$ for every $x>0$, so row 7 gives $x\sim x$. Zero is reflexive from the initial fact. On positive names row 7 now gives symmetry and transitivity.

Suppose $b\sim c$ and $c>0$. Put $L=D(c,b,ab)$ and $R'=D(c,b,ac)$. Row 6 gives $ab\sim L$ and $ac\sim R'$. Row 2 gives $R'\sim L$. Use row 7 first with common target $L$ to get $ab\sim R'$ and then with common target $R'$ to get $ab\sim ac$. The two required positive names are $R'$ and $ac$, so this works even at $ab=0$. Row 8 gives $Q(a)b\sim[a,b]$ for $a>0$. Both names are positive, so the converse also holds. Thus pairs respect changes of their second argument along a relation with positive target. The same row compares pairs with equivalent positive first arguments.

Take the quotient of positive names. Write $p$ for the class of $z=D(1,1,0)$ and $q$ for the class of 1. By row 6, $0\sim z$. If $0\sim x$ with $x>0$, changing the second entry of $[1,0]$, then the first entry of $[[1,0],1]$, then applying name 0 shows $z\sim D(1,1,x)$. Since $x\sim D(1,1,x)$, we obtain $x\sim z$. Therefore raw 0 has the unambiguous point $p$. We have $p\ne q$ since otherwise $0\sim1$.

Each name $f$ now acts on the points by application. Its value at $p$ is the point of $f0$, by $0\sim z$ and the application property. Its action need not be determined by its point. A raw pair with positive first name denotes the pair of the indicated points. The operation $T$ on points uses the action of name 0 on such pairs.

Call the actions represented maps. Initially restrict attention to the ones with positive names. Rows 3 and 4 give pointwise pairing and composition for them. In row 4 the left side $(ac)b$ interprets the action of the numerical name $ac$ at the point of $b$, and the right side $a(cb)$ is the corresponding composite. In fact the outer name $a$ can be zero. Row 8 provides every prefix $g(t)=[x,t]$. This is injective since $T([x,t],x)=t$ by row 6.

Let $f$ be the action of a positive name $c$ and $h_f$ the action of $H(c)$. Row 5 gives

$$
 f(h_f([f(t),y]))=f(t) \quad \text{for all points }t,y.
$$

The first name in the inner pair is positive because $c>0$. The reassociation is valid by row 4 because $H(c)>0$. For an injective prefix $g$, the map $t\mapsto h_g([g(t),g(t)])$ is represented by a positive name, and applying $g$ shows that it is identity. Now take $f$ to be identity with this positive name. Then $h_f([t,y])=t$. Thus we obtain a represented left projection $U$.

Composition with the identity gives a positive name for every represented map, including the action of 0. Composing $U$ with prefixes gives constants. In particular $R(t)=T(t,U(t))$ is represented, and $R([x,y])=y$. Finally for any represented $f$ choose a positive name and the corresponding $h_f$. Put $r_f(v)=h_f([v,v])$. Then

$$
 f(r_f(f(t)))=f(t).
$$

The other identities we need are $D(x,x,t)=t$ and $D(x,y,f(x))=D(x,y,f(y))$ by rows 6 and 2. Row 1 gives $(*)$ with $d$ the point of $Q(a)$ for a positive name $a$ of $f$. Take a positive representative $c$ for $y$. Each reading uses the positive raw index $Q(a)$, so the raw pairs are genuine. All these identities persist under congruences respecting pairing and the represented maps, with the same choices of names.

## 3. Obtaining all definable functions

Take a maximal congruence separating $p,q$, by unions of chains. Use the same notation in the resulting quotient. Every nonidentity congruence now identifies $p,q$. For $x\ne y$, write $e(t)=D(x,y,t)$ and define

$$
 u\equiv v\quad\Longleftrightarrow\quad
 e(f(u))=e(f(v))\text{ for every represented }f.
$$

This is a congruence. Composition covers unary actions, and pairing with a fixed element in either position is represented, so the two coordinates may be varied successively. Row 2 gives $x\equiv y$, whence $p\equiv q$. In particular $D(x,y,p)=D(x,y,q)$.

Put $h(t)=D(p,q,t)$ and $k=h(p)=h(q)$. The preceding congruence for $p,q$ applied to $f(t)=D(t,q,p)$ gives $h(k)=h(p)=k$. Choose $m$ from $p,q$ different from $k$. Then

$$
 N(x,y,t)=D(D(x,y,p),D(x,y,q),t)
$$

returns $t$ for unequal $x,y$ and $h(t)$ for equal ones. On the two truth values $m,k$ the latter is constantly $k$. Taking $m$ as true, we have inequality $N(x,y,m)$, negation $N(P,m,m)$ and conjunction $N(P,k,Q)$.

The point language contains equality, pairing, the represented maps and point parameters. For a represented test $P(x,y)$ form $g(t)=[U(t),P(U(t),R(t))]$. For $w=r_g([x,m])$ the equality $g(w)=[x,m]$ tests $\exists y\,P(x,y)$. A witness $y$ puts $[x,m]$ in the range using $[x,y]$. Conversely a successful test gives the witness $R(w)$ even if $w$ is outside the range of pairing.

Encoding tuples by pairs now gives tests for all point formulas by induction, as well as uniform witnesses on nonempty fibres. Applying this to graphs represents every definable total function. Since a definable function can send $p,q$ to any two prescribed points, $h(f(p))=h(f(q))$ shows that $h$ is constantly $k$ on the entire domain.

## 4. Getting a starting point into an invariant class

For any point $d$ define the class

$$
 C_d=\{T(d,T(d,y)): y\text{ a point}\}.
$$

Call these classes coded. Each is nonempty. For $d$ supplied by $(*)$, let $B_d$ be the range of $T(d,-)$. Then $T(d,-)$ agrees with $f$ on $B_d$, and $C_d=f[B_d]\subseteq B_d$. In particular $C_d$ is closed under $f$.

**Invariant classes.** Suppose $A$ is a nonempty definable class and $g$ is a definable map carrying $A$ into itself. Use the represented map $f$ equal to $g$ on $A$ and constant at a chosen point of $A$ elsewhere. The preceding $C_d$ is contained in $A$ and closed under $g$. It follows that a nonempty definable invariant class with no nonempty proper definable invariant subclass is itself coded. This argument works with parameters.

**Paths.** Fix $r\in A$. A path ending at $t$ is a coded $X\subseteq A$ containing $r,t$ and closed under the map $h_t$ given by

$$
 h_t(t)=r,\qquad h_t(x)=g(x)\quad (x\ne t).
$$

Require that $X$ have no nonempty proper coded subclass closed under $h_t$. By the invariant class argument this also rules out every nonempty proper definable subclass closed under $h_t$. The path condition is a point formula in the code of $X$ and in $t$. The singleton $\{r\}$ with endpoint $r$ is a path, since it is definable and minimal for $h_r$ and hence coded.

A path can be extended so its field contains $g[X]$ and still contains $X$. Write $w=g(t)$. If $w\in X$, keep the same path. Otherwise take $X'=X\cup\{w\}$ with endpoint $w$. The old edge $t\mapsto r$ becomes $t\mapsto w\mapsto r$. The new field is closed under $h_w$. Any nonempty definable subclass of $X'$ closed under $h_w$ meets $X$, because $w$ maps to $r$. Its intersection with $X$ is closed under $h_t$, since membership of $t$ forces membership of $w$ and then $r$. Thus it contains $X$ and also $w$. By minimality $X'$ is coded.

**Iteration.** Code each path by a pair consisting of its field code and endpoint. Use uniform choice to select an extension for each valid path code. Apply the invariant class argument to this definable operation on the nonempty definable class of valid codes. Some $C_e$ consists entirely of paths and is closed under extension. Therefore

$$
 D_e=\{x:\exists d,t\;([d,t]\in C_e\ \land\ x\in C_d)\}
$$

contains $r$, is contained in $A$, and is closed under $g$. This formula for $D_e$ is independent of $A,r,g$. In particular, for every definable class containing $r$ and closed under $g$, some such $D_e$ lies inside it and has those same two properties.

Let $L(r,g)$ be the intersection of all $D_e$ containing $r$ and closed under $g$, for a definable total $g$. This is definable by quantifying over the point $e$. It contains $r$, is closed under $g$, and is contained in every definable class with those properties. This proves induction on $L(r,g)$ for all definable predicates.

**Coding subsets.** Let $P$ be any definable predicate, and put $i(x)=p$ if $P(x)$ and $i(x)=q$ otherwise. On the class of pairs $[x,i(x)]$ use the map $[x,i(x)]\mapsto[g(x),i(g(x))]$ and start at $[r,i(r)]$. We get a $D_e$ inside this graph, containing the starting pair and closed under this map. Its first projection contains $L(r,g)$ by induction. Hence on $L(r,g)$,

$$
 P(x)\quad\Longleftrightarrow\quad Y_e(x),\qquad Y_e(x)\iff [x,p]\in D_e .
$$

The formula for $Y_e$ uses no parameter particular to the predicate except its code $e$.

## 5. Arithmetic and full comprehension

Choose $u\ne U(k)$. Set $S(x)=[u,x]$ and $\mathcal N=L(k,S)$. Then $S$ is injective, $k$ is outside its range, and $\mathcal N$ satisfies induction for all point formulas with parameters. In particular $\mathcal N=\{k\}\cup S[\mathcal N]$ by applying minimality to the right side.

For any definable $g:\mathcal N\to\mathcal N$ and $r\in\mathcal N$, define a total map $G$ by sending $[y,z]$ to $[S(y),g(z)]$ on pairs of numbers and using $[k,r]$ elsewhere. Put $L=L([k,r],G)$. Pairs of numbers are a definable inductive class for this start and map, so $L$ consists of pairs of numbers. By closure and then minimality,

$$
 L=\{[k,r]\}\cup\{[S(y),g(z)]:[y,z]\in L\}.
$$

Indeed the right side is contained in $L$ and is itself definable and inductive. At $k$ there is exactly one value because $S$ misses $k$. If $y$ has unique value $z$, then $S(y)$ has unique value $g(z)$ by the displayed equality and injectivity. Induction proves totality and functionality.

For fixed $x$ use $r=x$, $g=S$ to obtain $x+y$ at $y$. Next use $r=k$ and $g(z)=z+x$ to obtain $x\cdot y$. Both definitions are uniform in $x$ and give the arithmetic recursion equations. Together with induction, injectivity and $S(y)\ne k$, these yield the arithmetic axioms. If the language includes order, use $x<y$ iff $y=x+S(t)$ for some $t$.

For the set sort take the actual subsets of $\mathcal N$ given by $Y_d$, identifying equal extensions. Each second-order arithmetic formula translates to a point formula by ranging number variables over $\mathcal N$, set variables over point codes, using the reader for membership and extensional equality for sets. Consequently the subset defined by any such formula, including set quantifiers and parameters, has a code. This proves full comprehension. We have obtained a model of $Z_2$.

## 6. Building a realization from consistency of $Z_2$

For the converse use the equiconsistency of $Z_2$ with $\mathsf{ZFC}^{-}+\mathsf{HC}+(V=L)$, as stated in [Kanovei and Lyubetsky, Theorem 9](https://doi.org/10.3390/math11030726). Here Power Set is omitted, Collection is included, and every set can be well-ordered. Take a model of this theory by completeness. Its definable constructible order permits least choices from nonempty definable classes. Given a witness, separation on a constructible level containing it suffices, as the canonical order puts each earlier level first. All set recursions below take place inside the model.

Use the universe as the points, a default $o=\varnothing$, and disjoint injective tags for pairs $[x,t]$ and tables $K(A,F)$. The tags avoid $o$ and contain their components in their transitive closure. Require $o\in A$ and $F:A\to A$. Let $U([x,t])=x$ with default $o$. Define $T$ directly.

* $T([x,t],y)$ is $t$ if $x=y$ and $o$ otherwise.
* $T(K(A,F),y)$ is $F(y)$ if $y\in A$ and $o$ otherwise.
* For other first arguments the value is $o$.

Assign each standard numerical name $n$ a point $p_n$ and a definable action $F_n$ by external induction. After assigning each action construct a table $K_n$ as specified below.

* $p_0=o$. Let $F_0([x,y])=T(x,y)$ and use $o$ elsewhere. Then $F_0(o)=o$, as required by $0\,0=0$.
* For a positive even name $n=fx$, set $p_n=F_f(p_x)$. If $x>0$ use $F_n=F_f\circ F_x$. For $x=0$ we have $f>0$ and $n=H(f)$. Let $F_n(t)$ be the least preimage of $U(t)$ under $F_f$, with default $o$ if no preimage exists.
* For $n=[x,y]$ with $x>0$ set $p_n=[p_x,p_y]$ and let $F_n$ be pointwise pairing of $F_x,F_y$.
* For $n=Q(b)$ set $p_n=K_b$. At $b=0$, namely $n=1$, use $F_1=U$. At $b>0$ use $F_n(t)=[p_b,t]$.

The relevant subnames are strictly smaller, including $Q(b)>b$ for every $b$. At each stage $n$ after defining both $p_n$ and $F_n$ take

$$
 X_0=\{o\},\quad X_{i+1}=X_i\cup F_n[X_i],\quad
 A_n=\bigcup_{i\in\omega}X_i,\quad K_n=K(A_n,F_n\upharpoonright A_n).
$$

Replacement and Union yield the sequence, its union and the restricted map. The set $A_n$ contains $o$ and is closed under $F_n$. The definition of $T$ is independent of this assignment. In particular, constructing $K_n$ requires no prior use of that table. For every $y$, $v=T(K_n,y)$ belongs to $A_n$, so

$$
 T(K_n,v)=F_n(v).
$$

This proves row 1 with $n=a$ and $y=p_c$, even for $a=0$, since the point of $Q(0)=1$ is $K_0$. In this case $A_0=\{o\}$ because $F_0(o)=o$.

Interpret $x\sim y$ as $p_x=p_y$. A sequent holds if its conclusion is true whenever all its premises are true. POPWIP preserves this property. Row 7 is equality reasoning. Rows 3 and 4 follow by pointwise pairing and composition. In particular $cb>0$, so the pair $[cb,ab]$ uses ordinary pairing. The pair clause for $T$ gives rows 6 and 2. In row 5 the input to the action of $H(c)$ is a genuine pair whose first entry is in the range of $F_c$. Taking its left projection and choosing a preimage gives the required equation. Row 8 follows by the positive prefix clause. The initial sequent holds. The target $\vdash 0\sim1$ asserts $o=K_0$, which is false. Thus consistency of $Z_2$ implies that 2 is absent, completing the equivalence.

This mathematical proof concerns the numerical rows. The transition-table checks and the argument connecting the machine to numerical generation are separate.
