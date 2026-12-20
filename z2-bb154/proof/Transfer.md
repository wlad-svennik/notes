# From the ten inference rules to second-order arithmetic and back

The [ten rows](README.md#the-ten-rules) are oriented formulas about raw names. Reversing an atom can affect generation because the last variable $c$ must be positive. We have to derive enough symmetry before we can read the atoms as equations. The two reductions use different constructions.

## If the machine does not halt, build a model

By [table_checked](source/Numerical.lean), 2 is absent. Write $x\sim y$ if the system generates $I(x,y)$. Let $U$ denote application of raw name 0 and let $D(x,y,t)=U[[x,y],t]$.

### Elimination at a common right endpoint

Row G says that $y\sim t$ and $x\sim t$ give $x\sim y$ when $y>0$. To start the equivalence proof, fix $x>0$ and put $r=U[1,[x,0]]$. It is positive.

1. D gives $r\sim x$. Using it twice in G gives $r\sim r$.
2. H gives $x\sim D(r,r,x)$. Using that twice in G gives $x\sim x$.

Raw $0\sim0$ is the initial fact. For $x>0$, applying G to $x\sim y$ and $y\sim y$ gives $y\sim x$. This gives symmetry and transitivity on the positive names. No inference has to conclude $x\sim0$ for a positive $x$.

For $b\sim c$ with $c>0$, H gives both $fc\sim D(c,b,fc)$ and $fb\sim D(c,b,fb)$. B relates the two gated terms. They and $fc$ are positive, so transitivity followed by G gives $fb\sim fc$. This works even for $b=0$. See [Positive154.act](source/Positive.lean).

### Why the conditional pairing rule matters

For $a>0$, P with $c=a$ gives $K(a)b\sim[a,b]$. Applying the previous calculation with $f=K(a)$ lets us vary the second entry. To vary the first entry, use the premise $c\sim a$ in P to obtain $K(a)b\sim[c,b]$. The two facts together give $[a,b]\sim[c,b]$ for positive $a,c$. This is [the proof that pairing descends to the quotient](source/FromRows.lean).

### The representative of zero

Let $z=D(1,1,0)$. This name is positive, and H gives $0\sim z$. If $z\sim1$, symmetry gives $1\sim z$. Now G would give $0\sim1$, the forbidden target 2.

For any positive $x$ with $0\sim x$, prefix by $[1,1]$ and apply $U$. This gives $z\sim D(1,1,x)$. H also gives $x\sim D(1,1,x)$, hence $x\sim z$ by G. M supplies such an $x$. For a positive $f$, the relation $f0\sim fx$ thus identifies the point of $f0$ with the value of $f$ at the class of $z$. In particular, the point of 2 is $e=Hz$.

K gives composition, so the left side $(a\,1)c$ of L acts as $a(Hc)$. F gives pointwise pairing. D supplies left projection on pairs by prefixing with 1 and applying $U$. J and M yield selection and annihilation. These are proved in [FromRows.lean](source/FromRows.lean).

### Choosing the marker

Write $k=Q(0)[z,z]$ in the quotient. M gives $D(k,e,D(z,z,t))=z$ for every $t$. The diagonal law reduces this to $D(k,e,t)=z$. Any congruence identifying $k$ and $e$ would therefore identify every $t$ with $z$.

Choose a maximal congruence separating $k$ from $e$ by [the countable construction](source/Z2Fixed.lean). At least one of the two points remains distinct from $z$. Choose that point as a marker. Every strict extension collapses the quotient. [Universe154.lean](source/Universe154.lean) uses this property to construct equality tests and select witnesses. [Arithmetic154.lean](source/Arithmetic154.lean) and [Lower.lean](source/Lower.lean) recover a two-sorted model. [Backward.lean](source/Backward.lean) now excludes a refutation.

## If there is no refutation, exclude halting

[Define154.lean](source/Define154.lean) produces a countable presentation of a model. In [Points154.lean](source/Points154.lean), a point has a numerical tag and a set of marks. A pure point has no marks. Name 1 denotes pure one as a point and the map erasing the marks as a function.

The D row reserves $U[1,[x,y]]$ for projection. There are two potential conflicts in [the definition of U](source/Read154.lean).

* A diagonal input has a paired first field. Its tag differs from one.
* A graph code can have tag one. But for any input it represents, its body must contain a mark recording the output tag. Pure one has no such mark.

Thus the three clauses agree wherever required. The point and function associated with a raw name are tracked separately in [Realize154.lean](source/Realize154.lean). For $[0,j]$ with $j>0$, the function is the quantifier for $j-1$. The point uses the parity of $j$. Odd $E(0,a)$ selects a graph code for $a$, and even $I(b,c)$ selects a witness for $b$ at $c$. This accounts for the new orientations of R and W.

[Quant154.lean](source/Quant154.lean) supplies the quantifier. All admitted row instances hold, and detachment preserves truth. The target identifies pure zero with pure one, which have different tags. Hence 2 cannot be generated and the table does not halt. [EndToEnd.lean](source/EndToEnd.lean) combines the two implications.
