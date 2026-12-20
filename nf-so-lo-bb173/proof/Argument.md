# A calculus for a measured largest cardinal

R. Gutin · 20 December 2026

## What is being compared

Let $T_U$ have ZFC without Power Set, with well-ordering, Separation and Collection in the language with a predicate $U$. There is an inaccessible largest cardinal $\mu$, with power sets below it. The predicate gives a uniform normal ultrafilter on the available subsets of $\mu$. No set of *all* subsets of $\mu$ is required.

The proposed calibration is

$$
  2\notin\mathcal G \quad\longleftrightarrow\quad T_U\text{ has a model}.
$$

Here $\mathcal G$ is the least numerical closure in the machine theorem. Below I give a mathematical argument in ordinary metamathematics. Lean checks the literal binary machine, the numerical closure, and equivalence with existence of a point-and-map algebra (Upper.Realization). It also checks several consequences of non-generation, including selection for every represented test. The graph interpretation, measurement argument and tree construction below are written mathematics. No primitive recursive proof translation for them is claimed.

The further comparison with **pure NF + Small Ordinals + Large Ordinals** uses R. Gutin and E. Glazer, *Choice and Consistency Strength in NF and NFU*, version 15, Theorem 21.1 and §21.6, including M18–M24. That manuscript claims both the comparison with $T_U$ for NF + CS + SO + LO and elimination of CS for consistency strength. Those are written claims awaiting independent verification. This machine does not enumerate NF proofs directly.

## Reading the program

Use $I(x,y)=(x+y)(x+y+1)+2x$ and $E(x,y)=I(x,y)+1$. Each natural has a unique decoding by these two constructors, including $0=I(0,0)$. For the machine's proof language let $x\sim y$ be the number $I(x,y)$ and $p\Rightarrow q$ the number $E(p,q)$. Start with zero and the instances of the rows. Close under detachment of $q$ from $p$ and $E(p,q)$. The target is $2=I(0,1)$.

The program uses A, B, C for the three raw names $a,b,c$, Z for zero, star for $I$ and plus for successor. Letters are read in postfix order. The exact instantiations, their order, constructor orientations and reserved raw codes are in **Rows.md** and the accompanying checker. In the following display, letters can be renamed within their allowed ranges. The positive guard is always on $c$, and the last row also requires $a>0$.

Write $f x$ for the application name, $[x,y]$ for the pairing name, $u$ for the reader and $r$ for the evaluation map. The same raw name has a point interpretation and a map interpretation. No extensionality rule identifies maps when their points agree. Use

$$
  D(x,y,t)=u[[y,x],t],\qquad r_s(t)=r[t,s],\qquad H(t)=r_1(t).
$$

Let $q=b[c,Q(b)c]$, $e=b[c,a]$, $x=H(c)$ and $y=r_x(c)$. The exact table, including all guards and abbreviations, is in Rows.md. The letters G, T, B, D, P, F, K, M, R, S, L and E in the proof are the role labels in that table.

The guards and raw code conventions matter. A row above describes its role after an allowed substitution. The program has one orientation of each equality. Wherever the argument uses symmetry, both points have positive names. The occurrence of zero as payload in T keeps its stated direction. The guard in the final row is in addition to the positive guard on every row.

## From non-generation to a point algebra

Assume $2\notin\mathcal G$. On positive names write $v\sim w$ when their equality atom belongs to $\mathcal G$. For every positive $c$, D gives $t\sim c$ for a positive $t$. Apply G to the same premise twice to get $t\sim t$. With that comparison, T gives $v\sim D(t,t,v)$ for any raw $v$. Apply G twice to this premise when $v$ is positive to get $v\sim v$. G now yields symmetry and transitivity on positives. If all positive names agreed, T with payload zero and a reflexive comparison would give $0\sim D(1,1,0)$. Using $1\sim D(1,1,0)$ in G then gives $0\sim1$, contrary to the hypothesis.

For positive equivalent $c,a$, both orders of the comparison in T pass their payload. B thus makes every raw map $b$ respect equivalence of positive arguments. Application to a positive argument always gives a positive name. P shows that the pair respects equivalence in the first field by using the same prefix in two applications of P. It respects equivalence in the second field by applying this prefix map. This constructs a nontrivial point algebra with all the raw unary maps.

D gives a represented left projection $l([v,w])=v$. Fix any positive tag in D and prefix it using P, then apply the reader. The projection also shows that $u$ is onto. T gives $u[[v,v],w]=w$. This supplies an identity map by prefixing $[v,v]$. Composition K uses a positive inner name, so composing with this identity supplies a positive name for any raw map. F now gives pointwise pairing of arbitrary represented maps. Prefixing a point and projecting left yields every constant map.

Use the injective ordered pair

$$
  \langle v,w\rangle=[[v,v],w].
$$

Its two projections are $ll$ and $u$. Only this derived pair needs to be injective in both arguments. In R the second component $a c$ ranges over all points at each fixed positive $c$ by the constant maps. Thus R holds for all triples of points. The projection tags supplied by D give

$$
 r_s(1)\ne [r_s(1),r_s(1)]
$$

for every $s$. Equality would give $[v,w]=v$ for all $v,w$ by the two reader laws, contradicting the two projections of the derived ordered pair. Thus each index can store a bit.

## Obtaining a conditional with no greatest-element rule

Pass to a maximal proper congruence for pairing and all raw unary maps. To see existence, fix $c=1$ in E. Identifying the two compared points makes T and E identify every payload with the same point. Thus a chain of proper congruences has a proper union, and Zorn's lemma applies. Equivalently, enumerate the pairs of positive names and at each step extend the relation to include the next pair whenever possible while keeping the distinguished pair apart. The Lean proof uses this countable construction. All equations already obtained on the point algebra pass to the quotient, including the witnesses from M and S and every ordinary substitution of R, L and E. We use no claim that an arbitrary Horn implication is preserved by quotients.

In the simple algebra, B applied to constants gives symmetry in the first two arguments. Thus $D(v,w,f(w))=D(w,v,f(v))$ also yields $D(v,w,f(v))=D(w,v,f(w))$. For $v\ne w$, relate $i,j$ if

$$
 D(v,w,f(i))=D(v,w,f(j))
$$

for every represented unary map $f$. This is a congruence by composition, including composition with pairing on either side of a fixed parameter. It contains $v,w$ by B and symmetry. Simplicity makes it universal. Taking the identity shows that off the diagonal the output is independent of the payload.

Set $p=r_{H(1)}(1)$ and $h=H(1)$. Row E gives $p\ne h$ and $D(p,h,t)=p$ for all $t$. The point $p$ is itself a projection tag. Consequently

$$
 B_0(v,w,z)=D(D(v,w,p),D(v,w,h),z)
$$

returns $p$ for $v=w$ and $z$ otherwise. To branch between arbitrary outputs $i,j$, put $d=[i,i]$, $e=[j,j]$ and take

$$
 l\Big(u\big(u[B_0(v,w,[p,p]),[[d,d],e]]\big)\Big).
$$

In the equality case the first field is $p$, so the inner reader gives $[d,d]$, the outer reader gives $d$ and the result is $i$. In the inequality case the first field is $[p,p]$, so the corresponding values are $[[d,d],e]$, $e$ and $j$. All of these expressions use represented maps. This construction saves a separate row for a greatest element.

## Quantification, choice and coding

Write $v\leq w$ if $D(v,w,w)=v$. This is reflexive and antisymmetric by the preceding facts. M says that $Q(b)c$ is a witness at which $b[c,t]$ takes a least value as $t$ varies. In fact $q=D(q,e,e)$ expresses $q\leq e$ directly. Take $c=[k,k]$ to quantify in the last field of the derived pair. Any two or three specified points can be made the range of a represented unary map using the conditional and distinct parameters. There are infinitely many points externally, since the algebra is nontrivial and contains an injection of its square. Least values on pairs give totality. A failure of transitivity would give three distinct points forming a strict cycle with no least value. Thus this is a linear order.

In what follows *definable* allows point parameters and first-order formulas using pairing and the represented unary maps. Tuples use the derived pair. Every definable relation has a represented two-valued characteristic function. Atomic formulas and Boolean connectives use the conditional. Choose the lesser of two fixed values for truth, so the least-value operation implements existential quantification. The construction is induction on each ordinary formula. Every nonempty definable class of points has a least member, by outputting the input on the class and a fixed member otherwise, then minimizing. This includes classes of codes. The witness operation gives definable choice. For any definable $P(x,y)$ let a represented map return the lesser value when $P(x,y)$ holds and the greater one otherwise. Apply its witness map to $[x,x]$. If any $y$ satisfies the predicate the selected witness must satisfy it, by antisymmetry. In particular every total single-valued definable graph is represented by a unary map. This is the reason we can use just one evaluation in the projection tag. It lets us choose preimages even when they lie above every sampling index.

## An internal ultrafilter

Let $S=H[V]$, with $V$ the simple point algebra. The image is closed under pairing by R at index 1. For each point $t$ put

$$
 A_t=\{s\in S\mid r_s(t)=H(t)\}.
$$

S gives a member of every $A_t$. R and injectivity of the derived pair give $A_{\langle t,v\rangle}=A_t\cap A_v$. The family therefore generates a proper filter $\mathcal U$ on the definable subsets of $S$. Membership of a definable class $C$ in this filter means $\exists t\, A_t\subseteq C$. In particular this is itself a first-order test, also for families.

Row L supplies a point $k$ with

$$
 r_s(k)=r_s(f(s))\quad(s\in S)
$$

for every represented $f$. For a definable predicate on $S$ let $f$ output the marker $m$ on its truth set and $[m,m]$ elsewhere, using $m=1$. At every $s$, including the evaluating index 1, the two images differ by D and R. Thus the predicate is coded by the single point $k$, with decoding $r_s(k)=r_s(m)$. On the nonempty intersection $A_k\cap A_m\cap A_{[m,m]}$ the predicate has a constant truth value. This proves the ultrafilter assertion. Row E excludes a principal ultrafilter since $H(c)$ is missing from $A_c$. Consequently $S$ is infinite.

There are two uses of L here. Besides coding every definable subset, it gives the following concentration property for each represented $f$.

$$
 r_s(f(s))=H(k)\quad\text{for }\mathcal U\text{-almost every }s.
$$

In fact all values $r_s(t)$ lie strictly below $s$ for $s\in S$. To see this, write $s=H(c)$ and use the represented function equal to $t$ at $s$ and $c$ elsewhere. The corresponding $k$ has $H(k)=H(c)$ by concentration and nonprincipality. Hence $r_s(t)=r_s(k)<s$ by E. In particular, for each fixed $v\in S$, almost every $s$ is above $v$, by applying this observation on $A_c$ for a preimage $c$ of $v$.

## Unrolling the codes

Here are details of the set-theoretic interpretation. They are important when the starting structure is externally nonstandard. Sets of indices mean subsets of $S$ *coded by points*. Quantifying over such sets means quantifying over points with the preceding decoding. Every definable relation on any fixed finite power of $S$ has a code, by the derived tuple operation and definable comprehension just proved. Relations can be defined with parameters and with quantifiers over other codes. Equality of coded subsets means agreement at every index.

Use accessible rooted graphs with nodes in $S$, edges directed toward children, and the internal well-foundedness test that every coded nonempty subset of the nodes has a member with no child in that subset. Accessibility of nodes from the root can be defined by intersection of all coded successor-closed subsets containing the root. Both tests are first order on codes. Vertices, edges and root can be combined in one point by tuple coding. Allow repeated copies of the same subtree. Two graphs represent the same set when there is a coded bisimulation relating the roots. A bisimulation matches children in both directions. Membership means bisimilarity to the subtree at one of the root's children.

* Identity, reversal and composition of relations establish that bisimilarity is an equivalence. The union of all coded bisimulations between two fixed graphs is itself coded by comprehension and is a bisimulation. Thus equality is extensional by adjoining a pair of roots whose children match. Restriction to accessible subgraphs is harmless, by restricting the witnessing relation. All these operations are definable.
* The graph test implies set induction for every interpreted formula. If a property failed somewhere below a given root, take the coded subset of failing nodes and a minimal failure. This gives Foundation as well. No external well-foundedness assumption is used.
* The induced order on $S$ is internally a well-order by the least-member property. Represent each index by the subtree of its strict predecessors in this well-order, using a new root over the whole order to represent an ordinal $I$ of all the indices. Distinct initial segments cannot be bisimilar, by induction on the shorter segment. There is room for extra roots and disjoint copies. For example, fix two distinct elements of $S$, prefix the old indices by one of them and use a pair starting with the other for a new root.
* A definable family of graph codes indexed by a coded subset of $S$ gives one set of the represented objects. Use disjoint copies with node names $\langle i,t\rangle$ and one new root. The edge relation, the graph domain and the successors of the root are definable and hence coded. The union passes the well-foundedness test by restricting any nonempty test subset to a component it meets, or using the lone root. This construction also realizes functions between coded index sets as set graphs using the ordinary set-theoretic ordered pair.
* Empty Set and Pairing follow immediately. Union takes the family of grandchildren. Separation restricts the children using the translated formula. For Collection, index the requested witnesses by the children of the given root and pick the least point coding any witness for each child. The selection is a definable relation, so the copies construction applies even if there is no point representing the selector as a unary operation. Every set injects into $I$ by choosing the least child representing each member. These are set functions by the copies construction. Thus all sets are well-orderable. $I$ is infinite even internally since the injection of $S^2$ into $S$ gives a proper self-embedding of $I$ with a missed value. Equivalently, one obtains Infinity by taking the inductive closure of an initial index under a fixed injective nonsurjective successor and using its finite initial segments. In the ordinal presentation, if $I$ were finite it could have no such self-embedding, by finite induction. Either $I$ or its first infinite initial segment supplies an inductive set.
* The subsets of $I$ in the interpretation correspond precisely to the coded subsets of $S$. One direction forms a family of initial segments. The other tests interpreted membership of the initial segment at each index. Interpret $\mathcal U$ on these subsets using the formula above. A global choice order on the interpreted universe is obtained by comparing the least point codes of sets. Every nonempty definable class has a least code. The translations still apply to formulas with both this order and the ultrafilter. In particular Separation and Collection are available in this expanded language.

This gives ZFC without Power Set with a nonprincipal ultrafilter on the ordinal $I$. The identification with indices is used below. It remains to verify a completeness property. An arbitrary nonprincipal ultrafilter alone would give far too little.

## Countable completeness and normalization

Suppose an interpreted map $n:I\to\omega$ were unbounded modulo $\mathcal U$, so $\{s:n(s)\ge j\}\in\mathcal U$ for each internal natural $j$. Represent the naturals by the first $\omega$ indices in the internal well-order of $S$. Let $C(s,v)$ mean that $s$ is an index and $v$ represents a natural at most $n(s)$. Let $v\prec w$ mean that $w$ represents a natural and either $v$ represents a smaller natural or $v$ is outside this copy of $\omega$. These are definable binary tests on points.

Call $t$ eligible at $s$ if $C(s,H(t))$ and $r_s(t)=H(t)$. It wins if no eligible $u$ has $H(t)\prec H(u)$. Whenever eligible names exist, a winner exists. Indeed the eligible values form a definable, hence coded, nonempty subset of an internally finite interval of naturals. The maximum therefore exists by internal finite induction. The witness operation selects a represented $f$ giving a winner whenever possible. This uses no simultaneous choice of preimages for a nonstandard sequence.

By concentration $r_s(f(s))=v$ on a large set for some $v$. Choose one natural index above $v$ in the extended order, and take any preimage $u$ of that index under $H$. Both $C(s,H(u))$ and $r_s(u)=H(u)$ hold on large sets. Intersect these two sets with the first one. At any resulting $s$, the point $u$ is eligible, so $f(s)$ wins. Its value $H(f(s))=v$ is strictly below $H(u)$, a contradiction. A countable sequence of large sets whose intersection is small would give such an unbounded map by first failure. Internal finite intersections are large by induction in the expanded language. This proves countable completeness there.

Work henceforth inside that interpretation. There is a least ordinal $\lambda$ admitting an unbounded function modulo $\mathcal U$, where unbounded now means strictly above each fixed ordinal below $\lambda$ on a large set. For existence take the least initial segment of $I$ having measure one. It is a limit by nonprincipality. On it use the identity and extend arbitrarily to $I$. Minimality, cofinal maps and countable completeness make $\lambda$ an uncountable regular cardinal. Every function into a smaller nonzero ordinal is constant almost everywhere. Otherwise the least initial segment capturing almost all of its values would be a smaller limit admitting an unbounded function. First failure now gives closure under intersections of length less than $\lambda$.

Choose a least unbounded $g:I\to\lambda$ modulo the ultrafilter order. This uses no set of all functions. If there were no least one, iterate the definable choice of a strictly smaller unbounded function through $\omega$ using the global order and expanded Collection. Countable completeness gives an index with a descending sequence of ordinals, which is impossible. Push the measure forward by $g$ to obtain $U$ on $\lambda$. It is uniform and $\lambda$-complete. A regressive function on a large subset composed with $g$ is smaller than $g$ almost everywhere. By minimality it is bounded below $\lambda$ on a large set, hence constant there modulo measure. This proves normality.

For $\alpha<\lambda$ there cannot be an injection from $\lambda$ into the class of subsets of $\alpha$. For each coordinate choose the large side of its membership partition and intersect the $\alpha$ many choices. Uniformity leaves two distinct indices with the same subset. If the subsets had no enumeration of length less than $\lambda$, selecting the first unused subset in the global order by recursion through $\lambda$ would give just such an injection. The recursion is legitimate by Separation and Collection with the choice predicate. Hence the power set exists and has size below $\lambda$.

Finally restrict to objects whose transitive closures have size at most $\lambda$. This includes all subsets of $\lambda$, all the power sets just obtained and their size witnesses. Relativized Separation holds. For Collection choose one hereditary-small witness per input by the global order and use ambient Collection to form the range. The union of at most $\lambda$ many transitive closures, each of size at most $\lambda$, still has size at most $\lambda$. The same argument gives the remaining set operations, and well-orderings and cardinal comparisons of these sets remain available. The measure predicate restricts with no loss of subsets of $\lambda$ or relevant functions. Thus the restricted model satisfies $T_U$.

## From a model of the measured theory to non-generation

We give a realization in which the two target points differ. All finite objects and limits in this construction are internal to the model, except for the final ordinary induction on a proposed finite refutation.

### Definable choices

One can work in a relative constructible universe for the predicate $U$. Here are details to justify use of a definable well-order without assuming Power Set. Build the set stages of $L[U]$ by definability with the predicate restricted to the previous stage, using expanded Separation for the predicate on each set and Collection for the list of definable subsets and for recursions of set length. The hierarchy is transitive and contains the ordinals. It has its canonical definable stage and definition order. A nonempty definable subclass has a least element, by starting with a witness and looking through its stage.

For each fixed finite list of formulas closed under subformulas, start beyond the parameters. For all tuples at a stage and all the listed existential questions true in the hierarchy, collect bounds on the least stages of witnesses using ambient expanded Collection. Pass above the bounds and iterate through $\omega$. The union reflects the list by the witness criterion. Separation in the hierarchy follows by definability over such a stage, and the same bounds on witnesses to tuples in a proposed domain give Collection there. Pairing, Union, Infinity and well-ordering follow by the ordinary stage construction. This argument uses the expanded language throughout.

The old cardinal $\mu$ remains regular and uncountable. For each $\alpha<\mu$, the constructible subsets of $\alpha$ are bounded in the hierarchy using the ambient power set of $\alpha$ and Collection on the stages of appearance. Separation therefore gives their power set internally. It has cardinal below $\mu$ because otherwise the internal well-order would give an ambient injection of $\mu$ into the ambient power set of $\alpha$. On the subsets present, the original measure restricts to a normal uniform ultrafilter, by applying normality to the same regressive functions in the ambient model. The point construction uses only these facts and expanded Collection. It does not require $\mu$ to stay the largest cardinal in the hierarchy. This justifies using a definable global order for the rest of this direction.

### Trees and evaluations

Use finite ordered binary trees over tagged atoms. There are distinct special atoms $b_0$ and $t_1$ for the raw points zero and one, and one ground atom $g_\alpha$ for each $\alpha<\mu$. Denote a binary node by $[v,w]$. Let $S$ be the set of trees entirely over ground atoms. For $s\in S$ let $\rho(s)$ be its largest leaf index. Define

* $B_s$ to be the nonempty set of trees over ground atoms with labels strictly below $\rho(s)$ when $\rho(s)>0$.
* $B_s$ to be the trees over $b_0$ alone when $\rho(s)=0$.

Include one additional tagged atom for each available set function $g$ on $S$ with $g(s)\in B_s$. This is a class of atoms. The definition is noncircular since the $B_s$ use none of these additional atoms. Take all finite trees over the resulting class. Order pure $b_0$ trees first, then $S$ by $\rho$, then all remaining trees, putting $t_1$ last. Break ties by the definable global order. Every definable nonempty class has a least element, and $B_s$ lies strictly below $s$.

For $s\in S$, send a graph atom $g$ to $g(s)$. Send every other atom to $g_0$ when $\rho(s)>0$ and to $b_0$ otherwise. Extend by pairing to get $r_s$. Its range lies in $B_s$. Transport the given ultrafilter to $S$ along $\alpha\mapsto g_\alpha$. Every available function taking values in $B_s$ is almost everywhere constant with a value in $S$. Indeed on positive atom indices its largest leaf label is regressive. By normality this is constant on a large set. Below a fixed bound there are fewer than $\mu$ finite trees and completeness gives a constant value. Here completeness follows from uniformity and normality by the first-failure argument on a tail of $\mu$.

Define $r_{t_1}(x)=H(x)$ as the unique such limit of $s\mapsto r_s(x)$. Each graph in this definition is a set by expanded Collection and Separation. Intersecting two large sets shows that $H$ commutes with pairing. Every $v\in S$ is a limit by taking the graph equal to $v$ whenever $\rho(s)>\rho(v)$ and the default leaf elsewhere. In particular any large set of successful samples gives a name for a sampling index. For all other indices take the pairing extension of the constant atom assignment $g_0$. These extensions satisfy R everywhere. For any index the image of either special atom or a ground atom is again an atom.

### Reading and selecting

Interpret $r$ on a pair $[x,s]$ by $r_s(x)$. On nonpairs use $b_0$. In this paragraph use the order just defined. For the reader put

$$
 u[[v,w],x]=
 \begin{cases}
 x&v=w,\\
 \min(v,w)&v\ne w,
 \end{cases}
 \qquad
 u[p,[v,w]]=v\quad\text{when }p\text{ is an atom}.
$$

The domains are disjoint. Use $b_0$ otherwise. For each definable total map $f$ let $Q(f)$ send $x$ to the least witness $y$ at which $f[x,y]$ takes its least value. The definition uses the global order with parameters, even if the range is a proper class.

On these operations the diagonal and collapse rows hold. The minimum is attained and obeys M. Row E holds because the range of $r_{H(c)}$ lies strictly below $H(c)$. For S, choose an atom index $s$ with $r_s(c)=H(c)$ and a graph atom whose limit is $s$. For L use the graph atom of $s\mapsto r_s(f(s))$. All the chosen functions on the set $S$ exist by expanded Collection. The exceptional index $t_1$ is outside $S$. In particular, the storage equation places no demand on the value of $f$ at that special index.

### The raw names

Each natural name carries a point and a unary map independently. The specific clauses for zero, one, the arithmetic constructors, and reserved names are given in Rows.md, including their boundary cases. Composition for a positive inner name and pointwise pairing for a positive first field act on the *map* components. The map of $(b+1)\,0$ prefixes the point of $b$, while the map of $[0,b+1]$ selects witnesses for $b$. The point component of application is evaluation of the map on the input point. Only the point component is compared in $\sim$. One cannot substitute a point equality in the operator slot.

Interpret an atom $I(x,y)$ as equality of these two points, and a generated implication $E(p,q)$ by ordinary implication. The coding is unambiguous on the Horn expressions. In particular $0=I(0,0)$ is true. The clauses above and in Rows.md make every instance of each row true. Detachment preserves truth. The points $b_0$ and $t_1$ are distinct, so $2$ cannot be generated. For a nonstandard model one needs only the interpretations of the finitely many standard raw names appearing in a hypothetical refutation, each given by a fixed formula and parameters. No internal satisfaction predicate for the universe is required.

## Scope

This establishes the proposed model comparison at the level of the written argument. It does not certify a particular weak base theory in which the new comparison can be formalized. A claim of independence from the target theory under its own consistency hypothesis would require additional internal proof work. The size is an upper bound from one particular construction, with no minimality claim.
