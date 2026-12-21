# Fusion model transfers in both directions

R. Gutin · 21 December 2026

Let $H$ denote halting of the literal machine from the blank tape. For all three cases, Lean 4.35.0 proves

$$
 H \longleftrightarrow \operatorname{Proof}_T(\bot),
 \qquad
 \neg H \longleftrightarrow \exists M\; M\models T.
$$

The two proofs are `FusionModel.literal_iff` and `FusionModel.small_model_iff`. Each case compiles against its own transition table and numerical rows in a separate directory. The combined theorems include the exact text of both input files, the state count, the POPWIP and numerical equivalences, and the exclusion of every finite halting time.

| Machine | Finite refutation | From nonhalting | Converse and combined theorem |
| --- | --- | --- | --- |
| PA140 | `Arith.Proof (b:=false) .bot` | [PA](PA140/Transfer.lean) | [verified140](PA140/Converse.lean) |
| Z2_141 | `Arith.Proof (b:=true) .bot` | [Z₂](Z2_141/Transfer.lean) | [verified141](Z2_141/Converse.lean) |
| ZF145 | `ZF150.Proof .bot` | [ZF](ZF145/Transfer.lean) | [verified145](ZF145/Converse.lean) |

**Scope.** The proof of `runs_forever` constructs a separating valuation in ambient Lean, with no consistency hypothesis. Thus `halting_refutes` uses elimination of the contradiction obtained from a hypothetical halting time. It provides no algorithm translating POPWIP derivations into proofs in the object theory. In the other direction, `from_nonhalt` builds an actual model from the run hypothesis. Applying soundness gives `refutation_halts`. Combining the two arguments yields `consistent` for the selected proof calculus.

The paper constructs valuations inside possibly nonstandard models. The Lean proof uses external finite lists, Lean's natural numbers and a universe of small families. It does not formalise the paper's relative construction through completeness, the constructible universe or the equiconsistency result used for Z₂. A proof of a reduction over a weak base, or of independence within a target theory, requires further work. Checking the axiom dependencies of a theorem in Lean does not settle that question.

The arithmetic flags select languages. In PA the constructors for membership, set quantification and comprehension require an impossible equality. In Z₂ the set variables range over the model's set sort. Full comprehension here is a scheme in two-sorted first-order semantics. It does not equate that sort with the external powerset.

## The valuation criterion

[Valuation](Valuation.lean) proves `valuation_iff`. A separating assignment to the raw names that validates all eight guarded rows exists exactly when the machine does not halt. This criterion involves no proof derivations or infinite tape runs in the definition of an assignment. The sharper statement `guarded_iff` describes *every* premise-free atom on the first quotient.

$$
\vdash x\sim y \quad\Longleftrightarrow\quad
(\operatorname{pt}(x)=\operatorname{pt}(y))\land (y=0\Rightarrow x=0).
$$

Every row has a positive right name in its conclusion. Thus the only derivable atom with right name zero is the initial atom. The additional condition matters when a raw zero occurs in a premise. The lemma `of_equality` allows the ordinary equality valuations of the paper. The lemma `factor` proves that all row valuations factor as functions through the first quotient.

In each build `FusionModel.remaining` proves the equivalence

$$
\bigl(H\leftrightarrow \operatorname{Proof}_T(\bot)\bigr)
\quad\Longleftrightarrow\quad
\bigl(\operatorname{Con}(T)\to\texttt{HasValuation}\bigr).
$$

In each case, `consistency_valuation` discharges the right-hand side using the unconditional witness `has_valuation`. The proof of `runs_forever` uses the row equations and separation directly. It never needs to extract a model from nonhalting first.

## How the converse works

[Assignment](Assignment.lean) assigns a point $v_i$ and an action $F_i$ to every numerical name $i$. Application evaluates an action on a point. On the action side, positive arguments give composition, and the zero argument to a positive function name gives an inverse on its range. The point of name zero is fixed by the base action, covering the collision of zero with its own application. Each reserved name $Q(i)$ stores a table $K_i$. All recursive dependencies are proved smaller than the name being constructed. Equality of points need not imply equality of actions.

[RowTruth](RowTruth.lean) proves uniqueness of the decoding of a sequent, so each checked equation or implication applies to every presentation of its code. [SuffixRows](PA140/SuffixRows.lean) handles PA's reversed order. [PrefixRows](prefix/PrefixRows.lean) checks the seven shared prefix laws for Z₂ and ZF, including prefixing at zero. The remaining storage calculations use the following readers, written $R(x,y)$.

### PA140

[Dictionary](PA140/Dictionary.lean) uses finite trees. For every point $d$, a finite list covers all values $R(d,y)$ and excludes $d$ itself. For a table, the exclusion follows because any stored value is a strict subtree. For the root $o$, the sole output is the distinct point $q$. For $i>0$ the table $K_i$ pairs each listed value $x$ for $d=v_i$ with $F_i(x)$. Hence

$$
 R(K_i,d)=o,\qquad R(K_i,R(d,y))=F_i(R(d,y)).
$$

The empty table $K_0=q$ reads as $o$ everywhere. The inverse row must also work when a raw pair with zero payload denotes a table. The key projection returns the same point in the ordinary and reserved cases.

### Z2_141

[Orbit](Z2_141/Orbit.lean) stores the sequence $x_0=o$, $x_{n+1}=F_i(x_n)$. A read at any occurrence of $x_n$ returns $x_{n+1}$. A read outside the orbit returns $o$. Repeated values have the same successor, and the first result always belongs to the orbit. Therefore

$$
 R(K_i,R(K_i,y))=F_i(R(K_i,y)).
$$

### ZF145

[Tables](ZF145/Tables.lean) uses a type of tagged points in `Type 1`. For an action $f$, start at $o$ and iterate a small family bounding the outputs of $R(f(x),y)$ for arbitrary $y$. The union over the natural numbers gives a family $A_f$ indexed in `Type 0`. All graphs of endomorphisms of that family fit in a further small family, indexed by functions between its indices.

For $c>0$, set $f=F_c$ and $g=F_b$. The pair name $j=[c,b]$ has parent $c$. Its table carries the graph on $A_f$ of $x\mapsto R(f(x),g(x))$, which maps $A_f$ into itself by closure. Reading $K_c$ at $K_j$ selects that graph. Any first read from $K_c$ produces a graph code on $A_f$ or the root. Thus the second read lies in $A_f$, even if the two inputs were arbitrary. In particular,

$$
 s=R(K_c,K_j),\qquad v=R(R(K_c,v_a),v_b)
 \quad\Longrightarrow\quad R(s,v)=R(f(v),g(v)).
$$

Finally, `shrink` quotients the numerical names by equality of assigned points. This gives a small witness to `HasValuation`, including for ZF, without changing the truth of an atom. It does not lower the universe needed for the original construction.

## From nonhalting to a model

1. [Maximal](Maximal.lean) enumerates pairs of points by unpairing naturals. At stage n the construction extends the congruence to identify pair n if this can still separate the two distinguished points. The union is a maximal separating congruence. Unary operations are indexed by names throughout. Equal points need not give equal unary operations.
2. The [prefix](prefix/Axes.lean) and [suffix](suffix/Axes.lean) adapters put the key before the payload when coding tuples. PA reverses its native tuple order. The actual reader retains its original arguments. [World](World.lean) contains exactly the common operations used by the tests. It contains no storage axiom.
3. The off-diagonal gate equality on the two distinguished values follows from maximality. [Tests](Tests.lean) derives Boolean operations, witness selection, quantifiers and represented case splits using the inverse on each represented range. Only then does `Sep.simple` prove that every nonidentity congruence is universal.
4. [Definable](Definable.lean) formalises a point language with parameters, represented function symbols, pairing and reading. Structural induction yields a test with represented variable inputs. `Language.witnesses` selects a witness on each nonempty fibre and `Language.function` represents total functions from their definable graphs. [Common](Common.lean) connects the positive names, POPWIP and literal machine.

## Arithmetic

[PA storage](PA140/Storage.lean) derives an exceptional point by two-point interpolation at the identity name. It then gives a positive name with independently prescribed point and represented action. [Ranges](PA140/Ranges.lean) constructs coded empty sets, adjunction and separation. It discharges the existing `LocalReach` hypotheses and proves uniform definability of reachability.

[Z₂ storage](Z2_141/Storage.lean) descends the double reading. [Paths](Z2_141/Paths.lean) constructs a coded invariant subclass, extends paths, selects an extension uniformly, and applies the invariant-class result to the path codes themselves. Carrying a truth value along the resulting orbit supplies a single decoding relation for all definable subsets of the number domain.

[Iteration](Iteration.lean) states the common closure and minimality properties. [Arithmetic](Arithmetic.lean) proves the recursion equations and uniqueness by induction over that domain. [ArithSyntax](ArithSyntax.lean) defines finite Hilbert proofs with separate de Bruijn contexts and proves soundness. [Interpret](Interpret.lean) translates every formula, using a subtype of actual predicate extensions for the set sort. This includes quantification over sets within comprehension.

## ZF

[Storage](ZF145/Storage.lean) constructs the actual image required by `Descend.Image.uniformOfSimple`. [Small](ZF145/Small.lean) obtains products, deletion of one exceptional code, images, unions and Collection. A factor contained in the two trigger values is covered by the tag of the second trigger. Otherwise a third point activates both coordinates. This avoids counting small factors.

[Codes](ZF145/Codes.lean) chooses one bound before the subset predicate is supplied. [Inductive150](ZF145/Inductive150.lean) bounds the two-step range by Collection and encodes that range as a subset for the inductive field. This last distinction matters because a bound need not itself be successor-closed.

The construction reuses ZF150's internally well-founded graph codes, bisimulation, bundling and satisfaction proofs. This gives Foundation directly. The paper also describes a route through unrestricted graphs and a cumulative hierarchy. The unchanged [syntax](ZF145/ZFSyntax.lean) and [axiom checker](ZF145/ZFAxioms.lean) retain the namespace `ZF150`. The only machine in this build is ZF145. No earlier machine theorem is imported.

## Reproduction

With Lean 4.35.0, leanchecker and Python 3.10 or later, run from the parent proof directory

```sh
JOBS=2 python3 -B build.py
python3 -B negative_models.py
```

Each build uses a fresh case directory. To check only one case, add its directory name to both commands. For a repeat run supply the same fresh `--out` parent to both. The transfer sources and object files appear under `build/<case>/transfer/`. The module list, axiom checks and replay checks are in [check_models.py](../check_models.py). The [six mutation tests](../logs/storage-negative.log) cover the storage lemmas in both directions. On the converse side they store a constant in the PA dictionary, omit the successor in the Z₂ orbit and use the wrong family for the ZF graph. Each original must compile, and the modified file must fail inside the designated theorem.

This development adapts [ZF150](https://github.com/wlad-svennik/notes/tree/a82dadce5911fc36dce7ea9ed5abc95b0a21303f/zf-bb150/proof) and the [Fusion release](https://github.com/wlad-svennik/notes/tree/a82dadce5911fc36dce7ea9ed5abc95b0a21303f/fusion). The original machine tables, words, generated machine sources and Points files are unchanged.
