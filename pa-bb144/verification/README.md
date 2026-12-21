# PA by finite ranges in 144 working states

R. Gutin

This is a specialization of the 150-state ZF Fusion construction. Its 133-symbol word uses eight rows. A finite-range table replaces the ZF closure and storage condition. The inverse operation also supplies a first projection. The 144-state result is three states larger than the direct PA benchmark of 141.

The claim is an ordinary mathematical equivalence between inconsistency of first-order PA and blank-tape halting. The model comparison below is a paper argument. The finite checks in this archive concern the binary implementation. No end-to-end proof assistant certificate or formal weak-base proof transformation is claimed.

Run `sh verify.sh` with Python 3.10 or later. This regenerates the rows and all transitions, checks the startup and the controller by two methods, and runs command and fault tests. See `results.log`, `Bridge.md` and `Unary.md`. The file `machine.tm` has two rows for each state 0 through 143. Start in state 0 on blank zeros. The halt state is 144. The 93 fixed states and 51 decoder and comparison states together include all 144 working states.

## The numerical calculus

Use $P(x,y)=(x+y)(x+y+1)/2+y$, $I(x,y)=2P(y,x)$, $E(x,y)=I(x,y)+1$ and write

$$
fx=I(x,f),\quad [x,y]=E(y,x),\quad x\sim y=I(x,y),\quad u\Rightarrow v=E(u,v).
$$

Put $H(c)=c0$, $Q(c)=[0,c]$, $T(x,y)=0[x,y]$, $D(x,y,t)=T([x,t],y)$. Application associates to the left. Starting with 0 and the rows below, close under detaching $v$ from $u$ and $u\Rightarrow v$. The parameters $a,b,c$ are natural numbers with $c>0$ throughout. Row 8 also requires $a>0$.

$$
\begin{aligned}
1.\;&[cb,ab]\sim[c,a]b,\\
2.\;&(ac)b\sim a(cb),\\
3.\;&cb\sim(c\,H(c))[cb,a],\\
4.\;&D(c,b,ac)\sim D(c,b,ab),\\
5.\;&(b\sim c)\Rightarrow(a\sim D(c,b,a)),\\
6.\;&T(Q(a),c)\sim T(a(T(a,c)),c),\\
7.\;&(c\sim a)\Rightarrow((b\sim a)\Rightarrow(b\sim c)),\\
8.\;&(c\sim a)\Rightarrow([c,b]\sim Q(a)b).
\end{aligned}
$$

The target $2$ is $0\sim1$. The eight literal rows in machine order are generated in `rows.py`. Only the selected layout uses the equations justified here.

## From non-generation to a point algebra

Assume 2 is not generated and write $x\sim y$ for generation of that atom. Row 3 supplies an edge with positive endpoints. Row 7 used with it twice gives $r\sim r$ for some positive $r$. Row 5 yields $x\sim D(r,r,x)$ and row 7 yields reflexivity for every positive $x$. Reflexivity at 0 is the initial fact. Comparison with a reflexive edge gives symmetry of any edge with positive source. On positive names the relation is an equivalence by row 7.

If $b\sim c$ with $c>0$, rows 5 and 4 give $ab\sim ac$ by comparing at positive gate expressions, since $ac>0$. Row 8 therefore makes $[x,y]$ respect changes of a positive first name to an equivalent positive name, and changes of the second along any edge with positive target. Let $z=D(1,1,0)$. Then $0\sim z$ and $z>0$. If $0\sim x$ with $x>0$, applying the pair and action rules to the two nested pairs in $z$ gives $z\sim D(1,1,x)$, so $x\sim z$. This assigns zero the point $p$ of $z$ in the quotient of positive names. The point $q$ of 1 differs from $p$ by row 7 and the assumption. Each numerical name $a$ acts by a map $F_a$ on the quotient, also giving the expected point of $a0$ by $0\sim z$. Its action may depend on the name. A pair with positive first name represents the pair of the two points.

By rows 1, 2, 5 and 8 we have pointwise pairing of maps with positive first name, composition with positive inner name, $T([x,t],x)=t$, and the prefix $g(t)=[x,t]$ for each point $x$. In particular $g$ is injective. For every positive name $c$, rows 3 and 2 give

$$F_c(F_{H(c)}([F_c(t),s]))=F_c(t).$$

Taking $c$ to name $g$, the represented map $t\mapsto F_{H(c)}([g(t),g(t)])$ must be identity by injectivity. Its name is positive. Applying the same equation to a positive identity name gives a first projection $U([x,y])=x$. Composing with prefixes supplies constants. Every represented map now has a positive name by composition with identity. A second projection is $R(t)=T(t,U(t))$. The map $q_f(t)=F_{H(c)}([t,t])$ for a fixed positive name $c$ of $f$ satisfies $f(q_f(f(t)))=f(t)$.

## Definable functions

Take a maximal congruence on the points respecting the pairing and all represented unary maps while separating $p,q$. Such a congruence exists by the chain union argument. In the quotient all equations just obtained between operations persist. For any $x\ne y$ let $e(t)=D(x,y,t)$. The relation $r\equiv s$ iff $e(f(r))=e(f(s))$ for every represented $f$ is a congruence, by composition and the represented maps pairing with a constant in either position. It relates $x,y$ by row 4, hence relates $p,q$ by maximality.

Write $h(t)=D(p,q,t)$ and $k=h(p)=h(q)$. Using $f(t)=D(t,q,p)$ in that congruence gives $h(k)=k$. Choose $m$ from $p,q$ different from $k$. The operation

$$N(x,y,t)=D(D(x,y,p),D(x,y,q),t)$$

returns $t$ for unequal arguments and $h(t)$ for equal ones. On the Booleans $m,k$, meaning true and false, we get inequality as $N(x,y,m)$, negation as $N(P,m,m)$ and conjunction as $N(P,k,Q)$.

For a represented Boolean test $P(x,y)$ form $f(t)=[U(t),P(U(t),R(t))]$ and $w=q_f([x,m])$. Then $f(w)=[x,m]$ iff some $y$ passes, in which case $R(w)$ is a witness. Pairing and projections give the same construction for tuples. Formula induction now represents all first-order tests in the point language with parameters. Applying the witness construction to graphs gives all definable total functions and uniform selections on nonempty fibres, extended by a fixed default elsewhere. In particular $f(p),f(q)$ can take arbitrary prescribed values. The congruence argument therefore gives

$$T([x,t],y)=\begin{cases}t & x=y,\\ k_{x,y} & x\ne y.\end{cases}$$

Here $k_{x,y}=D(x,y,p)$ is independent of the payload $t$ for each fixed unequal pair. It can depend on both $x$ and $y$.

## The finite-range equation

The point and action of a positive name can be prescribed independently. To see this let $i$ be a positive identity name and $r$ its point. Suppose every positive $a$ has point $p_a=F_a(r)$. Fix $x$ and choose $t\ne r$ with $d=[x,t]\ne x$, possible since pairing is injective and there are at least four points. Select $w\ne k_{d,x}$ and a positive name $a$ with $F_a(r)=d$ and $F_a(t)=[x,w]$. The point of $Q(a)$ would be $[d,r]$. Evaluating row 6 at a representative of $x$ would give

$$k_{d,x}=T([d,r],x)=T(F_a(T(d,x)),x)=w,$$

a contradiction. Thus some positive $j$ has $p_j\ne F_j(r)$. The name $[i,j]$ acts as the injection $t\mapsto[t,F_j(t)]$ and its point $[r,p_j]$ is outside that range. Postcompose by a definable map taking this exceptional point to any desired $d$ and the injection outputs to any desired $f(t)$. The composition name has point $d$ and action $f$.

Consequently for any point $d$ and definable $f$ there is an $e$ with

$$T(e,b)=T(f(T(d,b)),b)\qquad\text{for all }b.\tag{*}$$

No reader $b\mapsto T(d,b)$ is injective. Otherwise prescribe $f(T(d,b))=[b,v(b)]$ for a definable $v(b)\ne T(b,b)$, with a default off the range. Then (*) yields $T(e,b)=v(b)$, impossible at $b=e$.

## Coding by disagreement

Use disjoint injections $J_0(x)=[p,x]$ and $J_1(x)=[q,x]$. A code consists of two readers $d_0,d_1$. Write $v_i(t)=T(d_i,t)$. At each input $t$ where $v_0(t)\ne v_1(t)$ require the pair of values to be $J_0(x),J_1(x)$ for some $x$. Require that each such $x$ occurs at only one input. The coded class consists of these $x$. All these conditions and membership are first-order. Equal readers code the empty class.

To adjoin a new point $y$ choose an input $b$ where the readers agree. If there were no such input then $v_0$ would be injective, contrary to the diagonal argument. Choose $i$ such that the common value at $b$ lies outside the range of $J_i$. The source keys $v_i(t)$ at the old disagreement inputs and at $b$ are all distinct. Label the old inputs with their old values $x$ and label $b$ with $y$.

For each $j=0,1$ use (*) with source $d_i$ and a definable $f_j$ taking each selected key $v_i(t)$ to $[t,J_j(x)]$, where $x$ is the label assigned to $t$. Give both functions the same default off the selected keys. At selected input $t$ the new readers have the desired two values. At any other input $u$, either they use the identical default, or their common source key belongs to some selected $t\ne u$. In that case both readers give $k_{t,u}$. Thus no extra disagreement is introduced. To perform separation take just the old inputs with desired labels and omit all other inputs from the selection. This gives a code for every definable subset.

## Interpreting PA

Choose a fixed injection $J(x)=[u,x]$ avoiding $k$ by taking $u\ne U(k)$.

For a definable total $F$ say $b$ is reachable from $a$ if there exists a coded $X$ containing both such that every coded $Y\subseteq X$ containing $a$ and closed under all $F$-edges within $X$ contains $b$. Singletons give reflexivity. Adjoining $F(b)$ to a witnessing $X$ proves closure by restricting any competing subset back to $X$. Separation on $X$ proves induction for every definable predicate containing $a$ and closed under $F$.

Use an injective successor $S=J$ and zero $k$. Take the numbers to be the points reachable from zero under $S$. For a definable operation $g$ preserving the numbers and a starting number $a$, use reachability from $[k,a]$ under $[x,y]\mapsto[S(x),g(y)]$, with a default elsewhere. All reachable points are number pairs, and every such point is the initial pair or the successor of a reachable point, by reachability induction. Ordinary induction on the first number now gives exactly one second number for each first number, using injectivity of $S$ and omission of zero. This supplies iteration. Starting from $a$ with successor gives addition, then starting from zero with addition of $a$ gives multiplication. The recursive equations, the successor axioms and induction for every translated formula give a model of PA.

## Realization in any model of PA

Use the model's numbers as points with default $o=0$. Reserve 1 as another atom. Use disjoint increasing numerical tags for ordered pairs and tables $K(d,L)$, where $L$ is an internally finite dictionary of numbers. Arrange all immediate fields and dictionary entries below their code, for instance by nested tagged Cantor pairing. Define $T([x,t],b)$ to equal $t$ if $b=x$ and $o$ otherwise. For a table compute $v=T(d,b)$, look up $j=L(v)$ with default $o$, and return $T(j,b)$. All other first arguments give $o$. This is a single PA-definable operation by bounded recursion on the first code with $b$ fixed. In every case $T(d,b)\le d$, by induction on $d$. This bound is important even in nonstandard models.

Assign points and PA-definable actions to standard numerical names by external induction. Give 0 point $o$ and action $F_0([x,y])=T(x,y)$, with default $o$ off pairs, so $F_0(o)=o$. Give 1 point 1 and any definable action. Positive even $fx$ has point $F_f(p_x)$, and for $x>0$ action $F_f\circ F_x$. At $x=0$ the name is $H(f)$ with $f>0$. Its action on $[u,v]$ selects the least $y$ satisfying $F_f(y)=u$, defaulting to $o$ on failure or malformed input. A name $[x,y]$ with $x>0$ has the paired point and pointwise paired action.

For $a>0$, give $Q(a)$ prefix action $t\mapsto[p_a,t]$ and point $K(p_a,L)$, with $L(v)=F_a(v)$ for every $v\le p_a$. The dictionary exists by PA induction on its length using the defining formula for this particular action. All dependencies use smaller names. This proves row 6 for $a>0$. When $a=0$, the raw $[0,c]$ is a table tag because $c>0$. Thus raw $T(0,c)$ has point $o$, as does its application by name 0. That application has a positive numerical name, so the right side of row 6 reads $T(o,p_c)=o$. The left side reads $T(1,p_c)=o$.

Interpret an even formula $I(x,y)$ as equality of points and an odd formula $E(u,v)$ as material implication between the decoded formulas. The pair and composition rules follow from the clauses above, the merged rule from least preimages, the gates from the pair reader and the final two rules from equality and the prefix action. The seed is true and detachment preserves truth. The target says $0=1$, so it cannot be generated. Together with the forward argument and first-order completeness this establishes the claimed consistency comparison.
