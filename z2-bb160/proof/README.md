# A 160-state binary machine for second-order arithmetic

R. Gutin · 19 December 2026

Starting in state 0 on a blank two-way tape, the [machine](source/machine.tm) halts if and only if full two-sorted second-order arithmetic $Z_2$ has a finite refutation. The [Lean theorem](source/Verify160.lean) `Z160.end_to_end` includes the exact transition text, 320 transitions, 160 working states, valid targets, one halt edge and accessibility of all labels in the control graph. Its final conjunct is

```lean
((∃ t, (run compact t ⟨0,0,0⟩).q = 160) ↔
 ∃ d : List Second.Instance, Second.check d = true)
```

Here `Second.check` is a Boolean checker for finite lists of ground instances. Graph accessibility allows either read bit at each step. It makes no assertion that the blank run visits every label.

The [178-symbol variant](variant178/README.md) also has 160 states. It changes the first rule and uses its own transition table and Lean project. The standalone file `Z2_160.tm` matches the main 179-symbol construction on this page.

After building both projects, run `python3 -B cross.py` to reproduce the [input swap checks](cross.log). Both proofs accept their own inputs and reject the other table and program.

## How the count fell

| Version | Schemata | Symbols | Distinct forks | Shared pairs | Extra comparison | Decoder | Other states | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [179 states](https://github.com/wlad-svennik/notes/tree/a7f2677780ab7ab40ef905a3cfe389b292151d44/z2-bb179) | 16 | 247 | 103 | 17 | 0 | 86 | 93 | 179 |
| [165 states](https://github.com/wlad-svennik/notes/tree/28b73c3f2e539827065cf03911ca31b55fc9042c/z2-bb165) | 12 | 204 | 86 | 14 | 0 | 72 | 93 | 165 |
| This machine | 10 | 179 | 81 | 15 | 1 | 67 | 93 | **160** |

The new program saves 25 symbols. Row H recovers application congruence together with B and G. Row L lets us store the values of functions on a suitable domain without a separate axiom that $H$ distributes over pairing. The program tree has five fewer distinct forks and shares one more pair. One additional state performs a comparison, giving a net saving of five states. The names 0 and 1 have exchanged their roles as maps since the 165-state version. The [decoder notes](decoder/README.md) give the layout and the limits of the matching bound.

A separate [Lean proof of the decoder bound](packing/README.md) allows opposite entries to a fork to be stored separately. For these two trees the 86 entries can share at most 20 pairs. The selected layout attains that count. The extra comparison brings the optimum in this model to 67. Run `python3 -B packing/check.py` to check that result separately.

## The ten rules

Write $p(x,y)=(x+y)(x+y+1)/2+y$, $I(x,y)=2p(y,x)$ and $E(x,y)=I(x,y)+1$. The order of the operands now depends on how the code is used.

| Expression | Code |
|---|---|
| Application $xy$ | $I(y,x)$ |
| Pair $[x,y]$ | $E(y,x)$ |
| Atom $x\sim y$ | $I(x,y)$ |
| Implication $u\Rightarrow v$ | $E(u,v)$ |

For example, the postfix string `BC*` represents the term $cb$ or the atom $b\sim c$. Only the term constructors reverse the arguments. We still have $1=[0,0]$ and $0\,0=0$.

Use the following abbreviations. In $Q(a)$ the increment $a+2$ acts on the raw numerical name.

$$
Hx=1x,\qquad L=[0,1],\qquad K(c)=c\,0,\qquad D(x,y,t)=0[[x,y],t],
$$

$$
Q(a)=[0,a+2],\qquad R(a)=[0,E(a,0)],\qquad W(a,c)=[0,I(c,a)].
$$

Start with 0, insert the indicated instances, and detach $v$ from $u$ and $u\Rightarrow v$. The target is $2=I(0,1)$. In every row $a,b,c$ are natural numbers with $c>0$. The last row also requires $a>0$. The order and orientations below agree with [Gate42.lean](source/Gate42.lean) and [word.txt](source/word.txt). Letters retain their old names to ease comparison.

| Row | Instance |
|---|---|
| L | $a(Hc)\sim 0[R(a),H[c,b]]$ |
| H | $(b\sim c)\Rightarrow(D(c,b,a)\sim a)$ |
| B | $D(c,b,ab)\sim D(c,b,ac)$ |
| M | $D(Q(a)c,H0,a[c,b])\sim 0$ |
| J | $H(a[c,W(a,c)])\sim Q(a)c$ |
| G | $(c\sim b)\Rightarrow((c\sim a)\Rightarrow(b\sim a))$ |
| F | $[cb,ab]\sim[c,a]b$ |
| K | $(ac)b\sim a(cb)$ |
| D | $c\sim L[c,a]$ |
| P | $(c\sim a)\Rightarrow([a,b]\sim K(c)b)$ |

The postfix alphabet uses `A B C Z` for $a,b,c,0$. The binary operation `*` computes $I$ and the unary operation `+` increments the top value. Thus `BC*+` represents $[c,b]$ and `Z+` represents $1$. The [independent renderer](decoder/rules.py) reconstructs all ten lines from the formulas above. The stack evaluator and the exceptional last-row restriction are formalized in `Gate42.literal`, `Gate42.dropped` and `Gate42.kept`.

## How the two rules disappear

### The guarded diagonal gives congruence

Work directly with the oriented relation $x\sim y$ meaning that $I(x,y)$ is generated. G lets us infer $u\sim v$ from $s\sim u$ and $s\sim v$ when the raw name $s$ is positive.

First take $t=L[1,0]$. D gives $1\sim t$, so G gives $t\sim t$. Since $t>0$, H yields $D(t,t,x)\sim x$ for every $x$. The left name is positive, so G again yields $x\sim x$, even when $x=0$. In particular H gives the diagonal law at every positive name.

Now assume $b\sim c$ and $c>0$. Write $X=D(c,b,ab)$ and $Y=D(c,b,ac)$. H yields $X\sim ab$ and $Y\sim ac$, while B yields $X\sim Y$. G applied to $X\sim Y$ and $X\sim ab$ gives $Y\sim ab$. G at $Y$ now gives $ab\sim ac$. Both anchors are positive. The proof in [FromRows](source/FromRows.lean) uses neither symmetry nor transitivity at this point.

The reflexive instance of P supplies prefixing by $c$ for $c>0$. The diagonal law gives every name a positive representative. [Z2Initial](source/Z2Initial.lean) turns these facts into the equivalence relation needed to form a quotient of points. The first coordinate of a pair can now use a positive representative. The name acting as a function remains a raw numeral.

### Store unary functions instead of coding pairs of numbers

Write $z$ for the point of 0, $U$ for the map of 0 and $e=Hz$ for the point of $1\,0$. The distinction between $z$ and $e$ matters. In raw arithmetic $1\,0=I(0,1)=2$, so the point $e$ is named by the target number, while generating the formula 2 means identifying the points named by 0 and 1.

The pair $\langle x,y\rangle=[[x,x],y]$ has projections $LL$ and $U$. Composition, prefixing and left projection give constant maps. Applying J and M to the constant $x$ gives $D(Hx,e,x)=z$, so $Hx=e$ implies $x=z$. For equality tests we use the corrected gate

$$
\Delta(x,y,t)=D(H(D(x,y,z)),e,D(x,y,t)).
$$

It vanishes at $t=z$, passes the payload on the diagonal and retains the property of B.

Set $k=Q(0)[z,z]$. Using the map $U$ and the first input $[z,z]$ in M gives $D(k,e,t)=z$ for every $t$, since $U[[z,z],t]=t$. Now set

$$
m=\langle k,\langle e,z\rangle\rangle.
$$

Any congruence identifying $m$ with $z$ also identifies $Um$ with $z$, since $Uz=z$. Projecting the first coordinates of $m$ and $Um$ identifies $k$ with $e$. The equality $D(k,e,t)=z$ then forces every point to coincide with $z$. If 2 is not generated, the points of 0 and 1 are distinct. We can therefore pass to a maximal congruence separating $m$ from $z$.

In this quotient a test can pass an arbitrary payload on success and output $z$ on failure. See [Z2Fixed](source/Z2Fixed.lean), in particular `split_any`. For a represented predicate $P(x,y)$, applying J and M to the test with payload $y$ gives a represented map that returns $Hy$ for some successful witness, and $e$ if there is none. This is `Lift.selectG` in [Universe160](source/Universe160.lean).

Call $h$ pure if $h=Ht$ for some $t$. Choose $d$ so that $[t,d]\ne z$ for all $t$, as in `Lift.existsD`. For pure $h$, the selector gives a represented operation

$$
s(h)=H[t,d]\quad\text{for some }t\text{ with }Ht=h.
$$

This value differs from $e$ by the implication $Hx=e\Rightarrow x=z$. With $V(k,x)=U[k,x]$, L ensures that every represented $f$ has a code $k$ satisfying $V(k,H[t,d])=f(Ht)$. Using the identity map recovers $h$ from $s(h)$, proving injectivity on pure inputs. No uniqueness of the preimage $t$ is needed.

Use the range of $s$ on pure points as the small domain, with zero $s(e)$ and successor $s$. By coding $f\circ s$ we can store $f$ on this domain. A set is represented by a code whose value is $e$ precisely at the members. The natural numbers form the intersection of the represented inductive sets. For iteration, a **unary partial table** stores the value at each index. Numeric entries must be justified by the seed or a preceding entry, and $e$ is available as an empty slot. The update and iteration proofs in [Arithmetic160](source/Arithmetic160.lean) give total addition and multiplication. This avoids requiring the small domain to be closed under pairing. [Lower](source/Lower.lean) supplies induction and comprehension for the full syntax.

### Interpreting all ten rules in the other direction

In [Realize160](source/Realize160.lean) a numerical name carries a point and a function. The point of $ab$ always results from applying the function of $a$ to the point of $b$. When $b>0$, its function is the composition of the two functions. Row K only needs this case. For $a>0$, the function of $a\,0$ can therefore be used for prefixing by $a$. The name $0\,0=0$ keeps the function $U$, which maps $z$ to $z$ because $z$ is outside the range of pairing in this model.

For $[0,j]$ with $j>0$, an even $j$ supplies a witness point and an odd $j$ supplies a graph code. Independently, the function at $j=1$ is the left projection and the function at $j\ge 2$ is the quantifier for name $j-2$. In particular $W(a,c)$ supplies its point, $Q(a)$ supplies its function, $R(a)$ supplies its point and $L$ supplies its function. The lemmas `nW`, `nQ`, `nR` and `nL` verify these readings, including the overlap of names. The graph for L is constructed by composing the desired map with the left projection in [Quant160](source/Quant160.lean).

## Reproduce the result

Use Python 3.9 or later, Lean 4.35.0 and the matching `leanchecker` on the path. No Mathlib, external solver or supplied object files are needed. From the extracted directory run

```sh
python3 build.py
```

The script checks the two input digests, compiles every module from source, audits the theorem dependencies and replays the project modules with `leanchecker`. It writes individual logs and a dependency graph to `build/`. Compilation defaults to a single job to limit peak memory. Set `NJ=2` for parallel compilation if memory permits. Set `REPLAY=0` to run just compilation and the axiom audit. The included [verification log](verification.log) records compilation, the axiom audit and the successful replay of all 147 modules. The script replays batches of at most 18 modules to limit memory use. For a separate, substantially more memory-intensive replay of the full verification and its imports, run from the project directory after compilation

```sh
(cd source && LEAN_PATH="$PWD/../build" leanchecker --fresh --verbose Verify160)
```

This [additional replay](fresh.log) passed.

For two optional negative controls, run `python3 negative.py` after the build. It bypasses the Python hash check and asks Lean to recheck copies with one altered write bit or one altered program symbol. Both mutations must be rejected. See [negative.log](negative.log).

The release uses `propext`, `Classical.choice` and `Quot.sound`. Neither the consistency of $Z_2$ nor the correctness of the compiler is an extra axiom. The two textual identities are proved without axioms. There are no admitted lemmas or uses of `native_decide`.

## Reading the proof

| Question | Starting point |
|---|---|
| Which file and computation are meant? | [BinaryTM](source/BinaryTM.lean), [Classic](source/Classic.lean), [Literal160](source/Literal160.lean) |
| Does halting coincide with deriving the numeral 2? | [Numerical](source/Numerical.lean), [Correspondence](source/Correspondence.lean), [Ready133](source/Ready133.lean) |
| What is a refutation? | [Ground](source/Ground.lean), [Certificate160](source/Certificate160.lean) |
| Why does this present full second-order arithmetic? | [Language](source/Language.lean), [Sound160](source/Sound160.lean), [Compact160](source/Compact160.lean), [Complete160](source/Complete160.lean), [Conventional160](source/Conventional160.lean) |
| How does a refutation imply halting? | [Backward](source/Backward.lean), [FromRows](source/FromRows.lean), [Universe160](source/Universe160.lean), [Arithmetic160](source/Arithmetic160.lean), [Lower](source/Lower.lean) |
| How does halting imply a refutation? | [EndToEnd](source/EndToEnd.lean), [Realize160](source/Realize160.lean), [Define160](source/Define160.lean), [Pair160](source/Pair160.lean), [Points160](source/Points160.lean), [Read160](source/Read160.lean), [Quant160](source/Quant160.lean) |
| Does Lean itself prove nonhalting? | [Standard160](source/Standard160.lean) |

### Independent reconstruction

Run `(cd decoder && python3 -B replay.py)` from the package root. The [finite checks](replay.log) rebuild the table from the program tree, exercise the startup and register routines, check the 2,372 instructions and 3,481 controller phases, and verify the restricted decoder bound. The Lean proof checks the table directly. It does not trust the Python checker, the matching calculation or the search.

### The physical machine

The [transition table](source/machine.tm) is identical to the separate file `Z2_160.tm`. Each row gives the current state, scanned bit, written bit, direction and next state. The only halt edge is `44 0 0 L 160`. The SHA-256 digest is

```text
7012875c40604c4b4542cbf606999463498bbd88043a3e142bee52df26f123bd
```

The tape is represented by two naturals. The low bit of the right half is under the head. The low bit of the left half is immediately to its left. Omitted high bits are blank. Two parsers yield a row array and a packed integer. Lean proves that the runs agree. A separate printer reproduces the entire source text from the row array. The rendered ten rows also match [word.txt](source/word.txt).

[Startup](source/Startup.lean) checks the first 431,118 tape steps. [Physical](source/Physical.lean) and its dependencies prove the unbounded simulation, including register installation and returns. [Correspondence](source/Correspondence.lean) relates it to program execution. The scheduler and the exception at the start of enumeration are handled before passing to [Gate42.Generated](source/Gate42.lean). The target is $2=I(0,1)$. The equivalence in `Z160.table_checked` quantifies over all times.

### The two logical directions

* **From nonhalting to a model.** The machine simulation gives failure to generate 2. The construction above yields a two-sorted model of the theory. Soundness rules out a finite refutation.
* **From consistency to nonhalting.** Finite satisfiability gives a countable two-sorted model. The number sort can be nonstandard. A point in the interpretation has a numerical tag and a represented set of marks. Pairing stores the two sets in disjoint columns. The reader can test a diagonal or read the graph of a function on pure inputs. For a universal test, take the least nonzero output tag, returning zero if none occurs. Only the numerical tag is minimized. The proof never requires a definable choice of an arbitrary set witness. Interpreting each raw name as both a point and an admissible map validates every oriented row and detachment while keeping 0 and 1 distinct.

The two implications are separate proofs in [EndToEnd](source/EndToEnd.lean) and its imports. They do not import the standard model.

### What is meant by consistency?

The proof uses the recursively axiomatized two-sorted theory, with induction and impredicative comprehension for every formula with number and set parameters. The underlying ground calculus has explicit witnesses for failed universal statements and for sets obtained by comprehension. A refutation is a finite unsatisfiable list of instances. `Second.check_correct` and `Second.finite_check` prove that the executable checker tests exactly this criterion. `Second.completeness` proves that absence of such a finite refutation is equivalent to existence of a model.

`Z160.nonhalting_iff_extensional` additionally gives the equivalence using extensional sets, arbitrary nested terms, equality in both sorts, and full formula induction and comprehension. The model quantifiers have Henkin semantics. The set domain need not contain every external subset of the number domain. The syntax here is a specific ground proof system whose soundness and completeness are proved in the package.

As a separate corollary, Lean can take the numbers to be `Nat` and sets to be `Nat → Prop`. Hence `Z160.never_reaches_160` proves that the blank run never halts. This is an external metatheorem in Lean. The package makes no claim that $Z_2$ proves its own consistency, that the reduction has been internalized in a particular weak arithmetic, or that 160 states are minimal.

### Provenance

The starting point was [the 179-state machine and proof](https://github.com/wlad-svennik/notes/tree/a7f2677780ab7ab40ef905a3cfe389b292151d44/z2-bb179). The register, controller and enumeration code derives from the NF family, including NF130, NF+AxCount and NF+CS. Some inherited filenames, namespaces and lemma names retain earlier numbers. The literal table fixes the count checked by Lean. No NF consistency assumption enters the proof.

### Further reduction attempts

The [local search](search/README.md) includes reproducible C++ experiments with changing control words. None of the 8,515 pairwise controller merges or 17,817 single-incoming-transition deletions with one further edit produced a smaller controller under the stated conditions.
