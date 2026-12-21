# A single table equation for second-order arithmetic

R. Gutin

The calculus below generates 2 exactly when $Z_2$ is inconsistent. Here $Z_2$ is two-sorted second-order arithmetic with induction and full impredicative comprehension with parameters, in the ordinary first-order proof system for the two sorts. The argument uses Henkin models. It does not assume the number domain is standard.

The key change to ZF Fusion 150 concerns the range of a table. For every definable map $f$ we want a table $d$ such that

$$
 T(d,[y,x])=T(f(T(d,y)),x).
 \tag{*}
$$

If $v=T(d,y)$, then the range of the table with index $f(v)$ lies inside the range of $d$. Equally important, the old argument $y$ lets us inspect that smaller table with any input $x$. We use this to code each definable subset separately. There is no requirement that the codes for all subsets of a fixed domain lie in a common table range.

## 1. The numerical program

Put $P(x,y)=(x+y)(x+y+1)/2+y$, $I(x,y)=2P(y,x)$ and $E(x,y)=I(x,y)+1$. Use the abbreviations

$$
\begin{aligned}
 fx&=I(x,f), & [x,y]&=E(y,x),\qquad
 x\sim y=I(x,y),\quad u\Rightarrow v=E(u,v),\\
 Q(b)&=[0,b], & H(c)&=c\,0,\\
 T(x,y)&=0[x,y], & D(x,y,t)&=T([x,t],y).
\end{aligned}
$$

Application associates to the left. Generate 0 and all instances of the following rows with $a,b\ge 0$ and $c>0$. The last row also requires $a>0$. Close under detachment from $u$ and $u\Rightarrow v$ to $v$.

$$
\begin{aligned}
(1)\quad &[cb,ab]\sim [c,a]b,\\
(2)\quad &(ac)b\sim a(cb),\\
(3)\quad &cb\sim (c H(c))([cb,a]),\\
(4)\quad &D(c,b,ac)\sim D(c,b,ab),\\
(5)\quad &(b\sim c)\Rightarrow(a\sim D(c,b,a)),\\
(6)\quad &T(Q(b),[a,c])\sim T(b(T(Q(b),a)),c),\\
(7)\quad &(c\sim a)\Rightarrow((b\sim a)\Rightarrow(b\sim c)),\\
(8)\quad &(c\sim a)\Rightarrow([c,b]\sim Q(a)b).
\end{aligned}
$$

The target is $0\sim 1$. In the postfix program, A, B, C, Z push $a,b,c,0$, the star forms $I$ and the plus increments the top. Row 6 uses the raw $Q(b)$, even at $b=0$. When $a=0$ the raw $[a,c]$ is $Q(c)$. Section 6 specifies an additional table clause for precisely this case. The preimage and projection are combined in row 3.

## 2. Obtaining a point structure when 2 is absent

Write $x\sim y$ also for the assertion that its code is generated. Row 3 has an instance $r\sim s$ with both endpoints positive, for example by setting all three variables to 1. Using the same premise in both positions in row 7 gives $r\sim r$. Row 5 now gives $x\sim D(r,r,x)$ for every $x>0$, so row 7 gives $x\sim x$. Zero is reflexive from the initial fact. On positive names row 7 now gives symmetry and transitivity.

Suppose $b\sim c$ and $c>0$. Put $L=D(c,b,ab)$ and $R'=D(c,b,ac)$. Row 5 gives $ab\sim L$ and $ac\sim R'$. Row 4 gives $R'\sim L$. Use row 7 first with common target $L$ to get $ab\sim R'$ and then with common target $R'$ to get $ab\sim ac$. The two required positive names are $R'$ and $ac$, so this works even at $ab=0$. Row 8 gives $[a,b]\sim Q(a)b$ for $a>0$. Both names are positive, so the converse also holds. Thus pairs respect changes of their second argument along a relation with positive target. The same row compares pairs with equivalent positive first arguments.

Take the quotient of positive names. Write $p$ for the class of $z=D(1,1,0)$ and $q$ for the class of 1. By row 5, $0\sim z$. If $0\sim x$ with $x>0$, changing the second entry of $[1,0]$, then the first entry of $[[1,0],1]$, then applying name 0 shows $z\sim D(1,1,x)$. Since $x\sim D(1,1,x)$, we obtain $x\sim z$. Therefore raw 0 has the unambiguous point $p$. We have $p\ne q$ since otherwise $0\sim1$.

Each name $f$ now acts on the points by application. Its value at $p$ is the point of $f0$, by $0\sim z$ and the application property. Its action need not be determined by its point. A raw pair with positive first name denotes the pair of the indicated points. The operation $T$ on points uses the action of name 0 on such pairs.

Call the actions represented maps. Initially restrict attention to the ones with positive names. Rows 1 and 2 give pointwise pairing and composition for them. In row 2 the left side $(ac)b$ interprets the action of the numerical name $ac$ at the point of $b$, and the right side $a(cb)$ is the corresponding composite. In fact the outer name $a$ can be zero. Row 8 provides every prefix $g(t)=[x,t]$. This is injective since $T([x,t],x)=t$ by row 5.

Let $f$ be the action of a positive name $c$ and $h_f$ the action of $H(c)$. Row 3 gives

$$
 f(h_f([f(t),y]))=f(t) \quad \text{for all points }t,y.
$$

The first name in the inner pair is positive because $c>0$. The reassociation is valid by row 2 because $H(c)>0$. For an injective prefix $g$, the map $t\mapsto h_g([g(t),g(t)])$ is represented by a positive name, and applying $g$ shows that it is identity. Now take $f$ to be identity with this positive name. Then $h_f([t,y])=t$. Thus we obtain a represented left projection $U$.

Composition with the identity gives a positive name for every represented map, including the action of 0. Composing $U$ with prefixes gives constants. In particular $R(t)=T(t,U(t))$ is represented, and $R([x,y])=y$. Finally for any represented $f$ choose a positive name and the corresponding $h_f$. Put $r_f(v)=h_f([v,v])$. Then

$$
 f(r_f(f(t)))=f(t).
$$

The other identities we need are $D(x,x,t)=t$ and $D(x,y,f(x))=D(x,y,f(y))$ by rows 5 and 4. Row 6 gives $(*)$ with $d$ the point of $Q(b)$ for a positive name $b$ of $f$. Take **positive** representatives $a,c$ for $y,x$ respectively. This ensures that $[a,c]$ denotes actual pairing. The inner value $T(Q(b),a)$ has a positive raw name and so does $b(T(Q(b),a))$. All the other pairs in this equation except the index $Q(b)$ therefore also denote actual pairing. All these identities persist under any further quotient respecting pairing and every represented map, with the same choices of names.

## 3. Obtaining all definable functions

Take a maximal congruence separating $p,q$, by unions of chains. Use the same notation in the resulting quotient. Every nonidentity congruence now identifies $p,q$. For $x\ne y$, write $e(t)=D(x,y,t)$ and define

$$
 u\equiv v\quad\Longleftrightarrow\quad
 e(f(u))=e(f(v))\text{ for every represented }f.
$$

This is a congruence. Composition covers unary actions, and pairing with a fixed element in either position is represented, so the two coordinates may be varied successively. Row 4 gives $x\equiv y$, whence $p\equiv q$. In particular $D(x,y,p)=D(x,y,q)$.

Put $h(t)=D(p,q,t)$ and $k=h(p)=h(q)$. The preceding congruence for $p,q$ applied to $f(t)=D(t,q,p)$ gives $h(k)=h(p)=k$. Choose $m$ from $p,q$ different from $k$. Then

$$
 N(x,y,t)=D(D(x,y,p),D(x,y,q),t)
$$

returns $t$ for unequal $x,y$ and $h(t)$ for equal ones. On the two truth values $m,k$ the latter is constantly $k$. Taking $m$ as true, we have inequality $N(x,y,m)$, negation $N(P,m,m)$ and conjunction $N(P,k,Q)$.

The point language contains equality, pairing, the represented maps and point parameters. For a represented test $P(x,y)$ form $g(t)=[U(t),P(U(t),R(t))]$. For $w=r_g([x,m])$ the equality $g(w)=[x,m]$ tests $\exists y\,P(x,y)$. A witness $y$ puts $[x,m]$ in the range using $[x,y]$. Conversely a successful test gives the witness $R(w)$ even if $w$ is outside the range of pairing.

Encoding tuples by pairs now gives tests for all point formulas by induction, as well as uniform witnesses on nonempty fibres. Applying this to graphs represents every definable total function. Since a definable function can send $p,q$ to any two prescribed points, $h(f(p))=h(f(q))$ shows that $h$ is constantly $k$ on the entire domain. In particular, with $M(v)=[p,v]$,

$$
 T(M(v),p)=v,\qquad T(M(v),q)=k.
$$

## 4. Bounding domains and coding their subsets

Write $B_d=\{T(d,y): y\text{ a point}\}$. Call a definable class small if it is contained in some $B_d$. By $(*)$, for every definable $f$ there is a $d$ such that $B_{f(v)}\subseteq B_d$ whenever $v\in B_d$. Call such $d$ a hull for $f$.

We first record why finite products of small domains are small.

* Every $B_a$ can be enlarged to a bound containing $k$. Use a hull for $f(k)=a$ and $f(v)=M(k)$ elsewhere. A table range is nonempty. Any element different from $k$ in the hull forces $k$ in as well, and then $B_a$ is included.
* Given $B_a,B_b$ both containing $k$, choose $u\in B_a$ distinct from $k$ unless $B_b$ already suffices. Set $f(k)=a$, $f(u)=b$ and $f(v)=M(k)$ otherwise. The hull contains $k$ because all the indicated ranges do. It therefore contains $B_a$, hence $u$, and then $B_b$.
* Let $X$ be small and $(Y_x)_{x\in X}$ a definable family of small classes. For each $x$ uniformly choose a bound $b(x)$ containing $Y_x\cup\{k\}$ in its range. The condition on the bound is first-order, so the witness construction applies. Choose $B_a$ containing $X\cup\{k\}$. Use $f(k)=a$, $f(x)=b(x)$ on $X$ away from $k$, and $M(k)$ elsewhere. Its hull contains $k$ and $X$, then all the required fibres except possibly $Y_k$. Add this one by finite union if needed.
* Singletons are small by $M$, so definable images are small by the family argument. For $X\times Y$, first take the image $\{[x,y]:y\in Y\}$ for each $x$, then take their union over $X$. This also gives all finite products by iteration.

Choose $u\ne R(k)$ and put $S(x)=[x,u]$. This is injective and misses $k$. A hull for $v\mapsto M(S(v))$ gives a range $B$ containing $k$ and closed under $S$.

For any small $X$ and definable $Y\subseteq X$, choose a bound $B_e$ containing $S[X]\cup\{k\}$. Take the map

$$
 f(v)=
 \begin{cases}
 e&v=k,\\
 {}[p,v]&v\in S[Y],\\
 {}[p,k]&\text{otherwise}.
 \end{cases}
$$

By $(*)$ take a table $d$ for this $f$. Every $B_{f(v)}$ contains $k$, so $k\in B_d$, whence $S[X]\subseteq B_d$. Now for $x\in X$,

$$
 x\in Y\quad\Longleftrightarrow\quad
 \exists y\;\big(T(d,y)=S(x)\ \land\ T(d,[y,p])=S(x)\big).
 \tag{reader}
$$

Indeed an input $y$ attaining $S(x)$ exists, and for **every** such input the second output is $T(f(S(x)),p)$. This is $S(x)$ for a member, and $k\ne S(x)$ otherwise. Thus one point $d$ codes the subset, and every point defines a subset by the reader. The parameter $e$ was only used to construct the code.

## 5. Arithmetic and full comprehension

Let $\mathcal N$ be the intersection of all coded subsets of $B$ containing $k$ and closed under $S$. This is a point formula quantifying over codes. The intersection contains $k$, is closed under $S$, and, like every definable subset of $B$, is coded. It satisfies induction for every point formula with parameters, since a definable inductive subset of $\mathcal N$ is among the subsets intersected. In particular $\mathcal N=\{k\}\cup S[\mathcal N]$.

Here is an explicit recursion argument. For definable $g:\mathcal N\to\mathcal N$ and $r\in\mathcal N$, intersect all coded relations on $\mathcal N^2$ containing $(k,r)$ and closed under $(y,z)\mapsto(S(y),g(z))$. Coding is available by the product and reader arguments. The resulting relation $L$ is definable uniformly in the parameters and is closed. It satisfies

$$
 L=\{(k,r)\}\cup\{(S(y),g(z)):(y,z)\in L\}.
$$

Every pair on the right lies in $L$ by closure. Its successor therefore belongs to the displayed image of $L$. Thus the right side contains the base pair and is closed. It is definable and hence coded, giving the reverse inclusion by minimality. At $k$ there is exactly one value since $S$ misses $k$. If $y$ has unique value $z$, then $S(y)$ has unique value $g(z)$ by the displayed equality and injectivity. Induction proves totality and functionality.

For fixed $x$ use $r=x$, $g=S$ to obtain $x+y$ at $y$. Next use $r=k$ and $g(z)=z+x$ to obtain $x\cdot y$. Both definitions are uniform in $x$ and give the arithmetic recursion equations. Together with induction, injectivity and $S(y)\ne k$, these yield the arithmetic axioms. If the language includes order, use $x<y$ iff $y=x+S(t)$ for some $t$.

For the set sort take the actual subsets of $\mathcal N$ given by the reader, identifying equal extensions. Each second-order arithmetic formula translates to a point formula by ranging number variables over $\mathcal N$, set variables over point codes, using the reader for membership and extensional equality for sets. Consequently the subset defined by any such formula, including set quantifiers and parameters, has a code. This proves full comprehension. We have obtained a model of $Z_2$.

## 6. Building a realization from consistency of $Z_2$

For the converse use the equiconsistency of $Z_2$ with $\mathsf{ZFC}^{-}+\mathsf{HC}+(V=L)$, as stated in [Kanovei and Lyubetsky, Theorem 9](https://doi.org/10.3390/math11030726). Here Power Set is omitted, Collection is included, and every set can be well-ordered. Take a model of this theory by completeness. Its definable constructible order permits least choices from nonempty definable classes. Given a witness, separation on a constructible level containing it suffices, as the canonical order puts each earlier level first. All set recursions below take place inside the model.

Use the universe as the points, a default $o=\varnothing$, and disjoint injective tags for pairs $[x,t]$ and tables $K(A,F,s)$. The tags avoid $o$ and contain their components in their transitive closure. A table requires $o\in A$ and a set function $F$ with domain $A$ and an arbitrary point annotation $s$. Define envelopes independently of $T$ by

$$
 O([x,t])=\{o,t\},\qquad O(K(A,F,s))=A,\qquad O(v)=\{o\}\text{ otherwise}.
$$

Let $U([x,t])=x$ with default $o$. Define $T$ as follows.

* $T([x,t],y)$ is $t$ if $x=y$ and $o$ otherwise.
* For a table $K=K(A,F,s)$ dispatch on the second argument. A pair $[y,x]$ supplies $y,x$ in that order. A table $K(A',F',s')$ supplies $y=o$ and $x=s'$. In either case compute $v=T(K,y)$ and $w=T(F(v),x)$. Return $w$ if it belongs to $A$, and $o$ otherwise.
* Return $o$ in every other case.

Both recursive calls are on strict components of the second argument. In the ordinary pair case these are its two entries. In the second-table case $o\in A'$ and the annotation $s'$ lies in the transitive closure of the table tag by construction. The two cases have disjoint tags.

To justify this definition without a set of all class functions, use the formula asserting existence of a finite evaluation tree with the indicated local clauses. Internal induction on the second argument under the transitive-closure relation proves, for every first argument, existence and uniqueness of a result in its envelope. In either recursive case the first subtree supplies $v\in A$, so the second subtree has a specified first argument $F(v)$. Joining the two trees proves existence. Uniqueness follows in the same order. This uses only internal finite trees, including when the model is externally ill-founded.

Assign each standard numerical name $n$ a point $p_n$ and a definable action $F_n$ by external induction. After assigning each action construct a table $K_n$ as specified below.

* $p_0=o$. Let $F_0([x,y])=T(x,y)$ and use $o$ elsewhere. Then $F_0(o)=o$, as required by $0\,0=0$.
* For a positive even name $n=fx$, set $p_n=F_f(p_x)$. If $x>0$ use $F_n=F_f\circ F_x$. For $x=0$ we have $f>0$ and $n=H(f)$. Let $F_n(t)$ be the least preimage of $U(t)$ under $F_f$, with default $o$ if no preimage exists.
* For $n=[x,y]$ with $x>0$ set $p_n=[p_x,p_y]$ and let $F_n$ be pointwise pairing of $F_x,F_y$.
* For $n=Q(b)$ set $p_n=K_b$. At $b=0$, namely $n=1$, use $F_1=U$. At $b>0$ use $F_n(t)=[p_b,t]$.

The relevant subnames are strictly smaller, including $Q(b)>b$ for every $b$. At each stage $n$ after defining both $p_n$ and $F_n$ take

$$
 X_0=\{o\},\qquad
 X_{i+1}=X_i\cup\bigcup_{v\in X_i}O(F_n(v)),\qquad
 A_n=\bigcup_{i\in\omega}X_i,\qquad
 K_n=K(A_n,F_n\upharpoonright A_n,p_n).
$$

The sequence, its union and the restriction are sets by Replacement and Union. The operation $T$ already has an independent definition, so constructing $K_n$ needs no use of that table before it exists. For $v=T(K_n,y)$ we have $v\in A_n$ and $O(F_n(v))\subseteq A_n$. Thus $T(F_n(v),x)\in A_n$ and validation always succeeds. This proves $(*)$ for $F_n$ and $K_n$, including $n=0$.

In particular row 6 holds for every $a,b\ge0$ and $c>0$. If $a>0$, use $(*)$ at $d=K_b$, $y=p_a$, $x=p_c$. If $a=0$, the raw pair $[0,c]$ denotes $K_c$, whose annotation is $p_c$. Dispatch on this second table gives

$$
 T(K_b,K_c)=T(F_b(T(K_b,o)),p_c).
$$

This is exactly the required instance since $p_0=o$. The envelope check succeeds by the same closure argument with $y=o$. Even at $b=0$, the first argument $b(T(Q(b),a))$ in the right-hand $T$ has positive raw name because $T(Q(b),a)>0$.

Interpret $I(x,y)$ as the assertion $p_x=p_y$ and $E(u,v)$ as material implication between the assertions coded by $u$ and $v$. This is well-founded numerically since the odd code exceeds both arguments. Row 7 is equality reasoning. Rows 1 and 2 follow by pointwise pairing and composition. In particular $cb>0$, so the pair $[cb,ab]$ uses ordinary pairing. The pair clause for $T$ gives rows 5 and 4. In row 3 the input to the action of $H(c)$ is a genuine pair whose first entry is in the range of $F_c$. Taking its left projection and choosing a preimage gives the required equation. Row 8 follows by the positive prefix clause. The initial 0 is true and detachment preserves truth. But 2 asserts $o=K_0$, which is false. Thus consistency of $Z_2$ implies that 2 is absent, completing the equivalence.

This mathematical proof concerns the numerical rows. The transition-table checks and the argument connecting the machine to numerical generation are separate.
