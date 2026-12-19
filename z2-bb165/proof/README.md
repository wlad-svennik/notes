# A 165-state binary machine for second-order arithmetic

R. Gutin · 19 December 2026

Starting in state 0 on a blank two-way tape, the [machine](source/machine.tm) halts if and only if full two-sorted second-order arithmetic $Z_2$ has a finite refutation. The [Lean theorem](source/Verify165.lean) `Z165.end_to_end` includes the exact transition text, 330 transitions, 165 working states, valid targets, one halt edge and accessibility of all labels in the control graph. Its final conjunct is

```lean
((∃ t, (run compact t ⟨0,0,0⟩).q = 165) ↔
 ∃ d : List Second.Instance, Second.check d = true)
```

Here `Second.check` is a Boolean checker for finite lists of ground instances. Graph accessibility allows either read bit at each step. It makes no assertion that the blank run visits every label.

## Where the fourteen states went

| Version | Rule schemata | Postfix symbols | Distinct decoder forks | Pairs of forks sharing a state | Decoder | Other states | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Previous machine](https://github.com/wlad-svennik/notes/tree/a7f2677780ab7ab40ef905a3cfe389b292151d44/z2-bb179) | 16 | 247 | 103 | 17 | 86 | 93 | 179 |
| Intermediate program | 12 | 204 | 94 | 18 | 76 | 93 | 169 |
| Supplied machine | 12 | 204 | 86 | 14 | 72 | 93 | **165** |

The first ten states came from eliminating four schemata and compressing the resulting program. To save four more, we changed how terms are encoded, reoriented and reordered the rules, and searched for a new binary tree. The program still has 204 symbols. The new tree has eight fewer distinct forks. It shares four fewer pairs, for a net saving of four states. The [decoder notes](decoder/README.md) explain the search and a lower bound restricted to this tree and sharing mechanism. Global minimality remains open.

## The twelve rules

Write $p(x,y)=(x+y)(x+y+1)/2+y$, $I(x,y)=2p(y,x)$ and $E(x,y)=I(x,y)+1$. The order of the operands now depends on how the code is used.

| Expression | Code |
|---|---|
| Application $xy$ | $I(y,x)$ |
| Pair $[x,y]$ | $E(y,x)$ |
| Atom $x\sim y$ | $I(x,y)$ |
| Implication $u\Rightarrow v$ | $E(u,v)$ |

For example, the postfix string `BC*` represents the term $cb$ or the atom $b\sim c$. Only the term constructors reverse the arguments. We still have $1=[0,0]$ and $0\,0=0$.

Use the following abbreviations.

$$
Hx=0x,\qquad L=[0,0\,1],\qquad K(x)=[0,xx],\qquad Q(a)=[0,[0,a]],
$$

$$
W(a,c)=[0,ac],\qquad D(x,y,t)=1[[x,y],t].
$$

Start with 0, insert the indicated instances, and detach $v$ from $u$ and $u\Rightarrow v$. The target is $2=I(0,1)$. In every row $a,b,c$ are natural numbers with $c>0$. The last row also requires $a>0$. The order and orientations below agree with [Gate42.lean](source/Gate42.lean) and [word.txt](source/word.txt). Letters retain their old names to ease comparison.

| Row | Instance |
|---|---|
| L | $1[Q(c),Hb]\sim c(Hb)$ |
| A | $H[c,b]\sim [Hc,Hb]$ |
| C | $(b\sim c)\Rightarrow(ac\sim ab)$ |
| B | $D(c,b,ac)\sim D(c,b,ab)$ |
| M | $D(Q(a)c,0,a[c,b])\sim 0$ |
| J | $H(a[c,W(a,c)])\sim Q(a)c$ |
| K | $b(ac)\sim (ba)c$ |
| F | $[cb,ab]\sim[c,a]b$ |
| H | $D(c,c,b)\sim b$ |
| D | $c\sim L[c,a]$ |
| G | $(c\sim b)\Rightarrow((c\sim a)\Rightarrow(b\sim a))$ |
| P | $(c\sim a)\Rightarrow([a,b]\sim K(c)b)$ |

The postfix alphabet uses `A B C Z` for $a,b,c,0$. The binary operation `*` computes $I$ and the unary operation `+` increments the top value. Thus `BC*+` represents $[c,b]$ and `Z+` represents $1$. The [independent renderer](decoder/rules.py) reconstructs all twelve lines from the formulas above. The stack evaluator and the exceptional last-row restriction are formalized in `Gate42.literal`, `Gate42.dropped` and `Gate42.kept`.

## Why the shorter rules suffice

The [quotient construction](source/FromRows.lean) and the [interpretation of arithmetic](source/Universe165.lean) make four changes to the 179-state proof.

1. **Use the diagonal as the right projection.** Put $\langle x,y\rangle=[[x,x],y]$. Row H gives $1\langle x,y\rangle\sim y$ and two applications of $L$ recover $x$. This replaces row O. The orientation of H matters even before taking a quotient. Both premises of G can use $D(1,1,a)\sim a$ with the same strictly positive source, proving $a\sim a$ for every $a$, including 0. In the arithmetic interpretation, quantifying the second coordinate now applies $Q(f)$ at $[x,x]$. Reading a code still uses the original pair $[k,x]$.
2. **Combine prefixing and congruence.** With $a=c>0$, the new P and reflexivity give $[c,b]\sim K(c)b$. Row G with the positive source $[c,b]$ then gives $K(c)b\sim[c,b]$. Likewise C gives $ac\sim ab$ from $b\sim c$, and G with the positive source $ac$ restores the usual orientation. Applying the prefix identity together with P gives congruence in the first coordinate for positive representatives. Acting by $K(c)$ gives congruence in the second. [Z2Initial](source/Z2Initial.lean) handles the positivity restrictions when deriving symmetry and transitivity. This replaces the old I and P with one rule.
3. **Use a different nonzero fixed point.** Work now in the quotient. For each $x$, composition of $L$ with a prefix map gives a constant map with value $x$. Applying J and M to it yields $D(Hx,0,x)=0$. If a separating congruence identified $H1$ with $0$, it would identify $0=D(H1,0,1)$ with $D(0,0,1)=1$. Thus $H1$ is nonzero. It is fixed because composition and $0\,0=0$ imply $H^2=H$. The successor marker can be $H1$, so the old row E requiring $H1=1$ is unnecessary.
4. **Correct the gate at zero.** Define
   $$\Delta(x,y,t)=D(H(D(x,y,0)),0,D(x,y,t)).$$
   The identity from step 3 gives $\Delta(x,y,0)=0$. On the diagonal, $D(x,x,0)=0$ gives $\Delta(x,x,t)=t$. Row B still holds for $\Delta$ because only the last argument of its outer gate varies. To transfer M, apply B with the map $H$ to obtain $D(Hx,0,0)=D(Hx,0,Hx)=0$, using idempotence and step 3. Thus the corrected gate satisfies all the required equations without row N. The proof constructs a name for this gate by composition, pairing and constants.

These steps reconstruct the operations needed for arithmetic. They do not assert that the old fixed-point or zero laws hold for the original names. The converse interpretation in [Realize165](source/Realize165.lean) checks the twelve oriented rules directly in a realization built from a model of $Z_2$.

### Why reusing a name works

A numerical name has both a point and a function in the [realization](source/Realize165.lean). When $c>0$, the point of $W(a,c)$ supplies the witness for J. The same name can have a different job as a function. For example, $K(c)=W(c,c)$ acts by prefixing $c$, while $L=W(0,1)$ acts by left projection. These two function cases are disjoint because the first uses a diagonal and the second an off-diagonal. The inner tag for $Q(a)$ is odd, so it avoids both cases. Lemmas `nW`, `nK`, `nL` and `nQ` check these identities.

Row L now requires a positive name for the map being read. The [construction of the universe](source/Universe165.lean) supplies such a name for each represented test. The proof of `codes` in [FromRows](source/FromRows.lean) makes that hypothesis explicit.

## Reproduce the result

Use Python 3.9 or later, Lean 4.35.0 and the matching `leanchecker` on the path. No Mathlib, external solver or supplied object files are needed. From the extracted directory run

```sh
python3 build.py
```

The script checks the two input digests, compiles every module from source, audits the theorem dependencies and replays the project modules with `leanchecker`. It writes individual logs and a dependency graph to `build/`. Compilation defaults to a single job to limit peak memory. Set `NJ=2` for parallel compilation if memory permits. Set `REPLAY=0` to run just compilation and the axiom audit. The included [verification log](verification.log) records compilation, the axiom audit and the successful replay of all 150 modules. The script replays batches of at most 18 modules to limit memory use. For a separate, substantially more memory-intensive replay of the certificate theorem and its imports, run from the project directory after compilation

```sh
(cd source && LEAN_PATH="$PWD/../build" leanchecker --fresh --verbose Certificate165)
```

For two optional negative controls, run `python3 negative.py` after the build. It bypasses the Python hash check and asks Lean to recheck copies with one altered write bit or one altered program symbol. Both mutations must be rejected. See [negative.log](negative.log).

The release uses `propext`, `Classical.choice` and `Quot.sound`. Neither the consistency of $Z_2$ nor the correctness of the compiler is an extra axiom. The two textual identities are proved without axioms. There are no admitted lemmas or uses of `native_decide`.

## Reading the proof

| Question | Starting point |
|---|---|
| Which file and computation are meant? | [BinaryTM](source/BinaryTM.lean), [Classic](source/Classic.lean), [Literal165](source/Literal165.lean) |
| Does halting coincide with deriving the numeral 2? | [Numerical](source/Numerical.lean), [Correspondence](source/Correspondence.lean), [Ready133](source/Ready133.lean) |
| What is a refutation? | [Ground](source/Ground.lean), [Certificate165](source/Certificate165.lean) |
| Why does this present full second-order arithmetic? | [Language](source/Language.lean), [Sound165](source/Sound165.lean), [Compact165](source/Compact165.lean), [Complete165](source/Complete165.lean), [Conventional165](source/Conventional165.lean) |
| How does a refutation imply halting? | [Backward](source/Backward.lean), [FromRows](source/FromRows.lean), [Universe165](source/Universe165.lean), [Arithmetic165](source/Arithmetic165.lean), [Lower](source/Lower.lean) |
| How does halting imply a refutation? | [EndToEnd](source/EndToEnd.lean), [Realize165](source/Realize165.lean), [Define165](source/Define165.lean), [Pair165](source/Pair165.lean), [Points165](source/Points165.lean), [Read165](source/Read165.lean), [Quant165](source/Quant165.lean) |
| Does Lean itself prove nonhalting? | [Standard165](source/Standard165.lean) |

### Independent reconstruction

Run `(cd decoder && python3 -B replay.py)` from the package root. The [finite checks](replay.log) rebuild the table from the program tree, exercise the startup and register routines, check the 2,730 instructions and 4,008 controller phases, and verify the restricted decoder bound. The [merge and deletion experiments](decoder/README.md) test local changes to this table. The Lean proof checks the table directly. It does not trust the Python checker, the matching calculation or the search.

### The physical machine

The [transition table](source/machine.tm) is identical to the separate file `Z2_165.tm`. Each row gives the current state, scanned bit, written bit, direction and next state. The only halt edge is `44 0 0 L 165`. The SHA-256 digest is

```text
00e7258b35782c727f2d0d8c9f95c5ef0d52399e9fd25be62704a0a3f4bb5802
```

The tape is represented by two naturals. The low bit of the right half is under the head. The low bit of the left half is immediately to its left. Omitted high bits are blank. Two parsers yield a row array and a packed integer. Lean proves that the runs agree. A separate printer reproduces the entire source text from the row array. The rendered twelve rows also match [word.txt](source/word.txt).

[Startup](source/Startup.lean) checks the first 432,108 tape steps. [Physical](source/Physical.lean) and its dependencies prove the unbounded simulation, including register installation and returns. [Correspondence](source/Correspondence.lean) relates it to program execution. The scheduler and the exception at the start of enumeration are handled before passing to [Gate42.Generated](source/Gate42.lean). The target is $2=I(0,1)$. The equivalence in `Z165.table_checked` quantifies over all times.

### The two logical directions

* **From nonhalting to a model.** Failure to generate 2 separates the points named by 0 and 1. Positive representatives allow the oriented rows to induce an equivalence relation. Passing to a maximal separating congruence yields equality tests and a class of representable predicates. On the fixed points of $H$, zero is $\langle z,z\rangle$ and successor takes $x$ to $\langle w,x\rangle$, where $w=H1$. The number domain is the intersection of the represented inductive sets. Iteration gives total addition and multiplication. The formula induction supplies full comprehension. Soundness excludes a finite refutation.
* **From consistency to nonhalting.** Finite satisfiability gives a countable two-sorted model. The number sort can be nonstandard. A point in the interpretation has a numerical tag and a represented set of marks. Pairing stores the two sets in disjoint columns. The reader can test a diagonal or read the graph of a function on pure inputs. For a universal test, take the least nonzero output tag, returning zero if none occurs. Only the numerical tag is minimized. The proof never requires a definable choice of an arbitrary set witness. Interpreting each raw name as both a point and an admissible map validates every oriented row and detachment while keeping 0 and 1 distinct.

The two implications are separate proofs in [EndToEnd](source/EndToEnd.lean) and its imports. They do not import the standard model.

### What is meant by consistency?

The proof uses the recursively axiomatized two-sorted theory, with induction and impredicative comprehension for every formula with number and set parameters. The underlying ground calculus has explicit witnesses for failed universal statements and for sets obtained by comprehension. A refutation is a finite unsatisfiable list of instances. `Second.check_correct` and `Second.finite_check` prove that the executable checker tests exactly this criterion. `Second.completeness` proves that absence of such a finite refutation is equivalent to existence of a model.

`Z165.nonhalting_iff_extensional` additionally gives the equivalence using extensional sets, arbitrary nested terms, equality in both sorts, and full formula induction and comprehension. The model quantifiers have Henkin semantics. The set domain need not contain every external subset of the number domain. The syntax here is a specific ground proof system whose soundness and completeness are proved in the package.

As a separate corollary, Lean can take the numbers to be `Nat` and sets to be `Nat → Prop`. Hence `Z165.never_reaches_165` proves that the blank run never halts. This is an external metatheorem in Lean. The package makes no claim that $Z_2$ proves its own consistency, that the reduction has been internalized in a particular weak arithmetic, or that 165 states are minimal.

### Provenance

The starting point was [the 179-state machine and proof](https://github.com/wlad-svennik/notes/tree/a7f2677780ab7ab40ef905a3cfe389b292151d44/z2-bb179). The register, controller and enumeration code derives from the NF family, including NF130, NF+AxCount and NF+CS. Some inherited filenames, namespaces and lemma names retain earlier numbers. The literal table fixes the count checked by Lean. No NF consistency assumption enters the proof.
