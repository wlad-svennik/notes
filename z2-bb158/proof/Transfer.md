# From failure to generate 2 to a model

[Backward.lean](source/Backward.lean) proves `Z158.halts_of_refutation` by contraposition. The key change from 159 states is the order of the two choices in [maximalMarked](source/FromRows.lean). We choose the congruence before choosing the marker.

## Positive names

[Positive.lean](source/Positive.lean) establishes the following facts. Write $x\sim y$ when the atom is generated. On strictly positive names this is an equivalence. D and G give reflexivity, then G gives symmetry and transitivity. If $c\sim b$ with $c>0$, H relates both $fc$ and $fb$ to their gated versions and B identifies those versions. This proves $fc\sim fb$ whenever $fb>0$. In particular every raw function acts on the quotient of positive names, including the function 0.

Use $z=D(1,1,0)$ as the positive representative of zero. For any positive $x\sim0$, prefix both arguments by $[1,1]$ using P and the positive function $K([1,1])$. Both pairs are positive, so applying 0 gives $D(1,1,x)\sim z$, hence $x\sim z$. M supplies such a positive $x$. Thus identifying $z$ with 1 would generate $0\sim1$ by G at $x$. For a positive function $f$, applying it to the two edges from $x$ to 0 and $z$ shows that the point of $f0$ is its value at $z$. In particular the point of 2 is $e=Hz$. This argument does not require $U(z)=z$ for the map $U$ of raw 0.

P gives well-defined pairing in both places, using prefix maps for the second place. K and F give composition and pointwise pairing with the same positivity restrictions as before. D gives left projection by composing $U$ with prefixing by 2. The diagonal gate gives the second projection on $[[x,x],y]$. With positive representatives in the argument positions, L, J, M and B give exactly the graph, selection, annihilation and coequalizing laws used in [FromRows](source/FromRows.lean).

## Choosing the marker

Set $k=Q(0)[z,z]$. M and the diagonal law give $D(k,e,t)=z$ for all $t$. Consequently any congruence identifying $k,e$ is universal. Take a maximal congruence separating these two points by the countable construction in [Z2Fixed.Data.maximal_pair](source/Z2Fixed.lean). Choose a marker distinct from $z$ modulo this congruence, for instance whichever of $k,e$ is distinct. Every strictly larger congruence is universal. In the proof of `split_any` the auxiliary congruence contains the chosen congruence and identifies the marker with zero, so it is universal. This replaces the old use of a marker chosen before maximization.

The corrected gate and the quantifier now give the same equality tests and witness selection as in [Universe158](source/Universe158.lean). Its construction of a domain of pure arguments, the coding of represented maps by L, and the arithmetic interpretation in [Arithmetic158](source/Arithmetic158.lean) and [Lower](source/Lower.lean) use these laws unchanged. They yield a two-sorted model, excluding a finite refutation by soundness.
