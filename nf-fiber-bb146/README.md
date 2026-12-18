# A 146-state binary Turing machine for NF + Cantorian Sets

R. Gutin · 18 December 2026

[The 146-state machine](machine.tm) starts on a blank two-way tape. Its exact halting criterion is

$$
\mathrm{Halt}(M_{146})\quad\Longleftrightarrow\quad
\mathrm{NF}+\mathrm{CS}\vdash\bot.
$$

The [Lean endpoint](proof/FiniteMahlo146.lean) includes the serialized table and the [equivalence for full CS](proof/Verified146.lean). The table is unchanged from the original fiber-logic release. This improves on the [147-state machines](https://github.com/wlad-svennik/notes/tree/main/nf-cs-bb147) by one working state. Consistency and the actual halting outcome remain open.

## Why the last rule suffices

Write $TX$ for the singleton image of $X$. A set is strong if its singleton graph is a set. CS says that each $X$ admitting an internal bijection to $TX$ is strong.

* **Nonhalting gives consistency.** The fiber rule gives a strong fiber, without specifying which one. A shift of rows in $\mathcal P(N\times X)$ embeds $T^4X$ into every candidate fiber when $X$ injects into $TX$. This recovers strength for all Cantorian sets. See [the lower implication](proof/NFCSLower146.lean).
* **Consistency gives nonhalting.** From consistency of NF+CS the [tower construction](proof/InjectionTower146.lean) produces a new model where an injection $X\hookrightarrow TX$ suffices. [Taking inverse images](proof/Preimage146.lean) converts this to the surjection principle required by the fiber logic.

[The mathematical argument](Proof.md) explains the two constructions. The stronger injection property is established in the constructed model. The proof leaves open whether CS implies it in every NF model.

The [separate theorem](OneSided146.lean) proves that the injection and surjection principles are equivalent within any NF model. It also characterizes consistency of NF+CS by the existence of an NF model satisfying the injection principle.

## Finite Mahlo transfer

Let $T_n$ be ZFC plus one sentence asserting the existence of an $n$-Mahlo cardinal. Level zero means inaccessible. The [finite proof argument](proof/FiniteLevels146.lean), reused from the 147-state release, gives

$$
\begin{aligned}
\mathrm{Halt}(M_{146})&\iff \exists n\in\mathbb N,\ T_n\vdash\bot,\\
\neg\mathrm{Halt}(M_{146})&\iff \forall n\in\mathbb N,\ \mathrm{Con}(T_n).
\end{aligned}
$$

These statements concern the full scheme. There is no claim that a refutation must occur at a particular fixed level or that the arithmetic translations have been formalized in EFA for this table.

## The one-state reduction

Lean [checks every surviving transition](Reduction146.lean) against the [earlier 147-state table](reference147.tm). In the old numbering, change the destination of state 137 on reading 1 from 136 to 74, leaving the write and motion unchanged. Delete both rows of state 136. Subtract one from every surviving state number above 136, including the halt label.

The first six rows of the [reference program](reference147-word.txt) and the [new program](word.txt) agree. The last row shrinks from 50 letters to 38. The state after 431,118 steps on the new blank tape is 127. The [reduction check](reduction.log) establishes the edit and these counts. The proof of the halting criterion proceeds independently from the new table.

## What the final row does

Write application by juxtaposition, associating to the left. A model of [Fiber.System](proof/FiberLogic.lean) has binary application, a unary operation $H$, and elements $J,G$. It satisfies

$$
JJ=J,\qquad J\ne G,\qquad J(Hx)y=x,\qquad Gctx=c(Hx)(tx),\qquad (Hx)xy=y.
$$

For each $b,c$ there is a witness $v$ such that, for all $a$,

$$
(H(cv))(bv)(ab)=(Hc)b(ac).
$$

Put $F_s(t)=s(H(s(tJ)))$. For each $s$ there is a witness $w$ such that, with $d=s(wJ)$, for all $x$,

$$
(Hd)(F_s(sx))(sx)=w(Hx).
$$

When $F_s(sx)=d$, the diagonal law gives $w(Hx)=sx$. The same witness works for every $x$ in that case. The [144-symbol word](word.txt) implements this with a 38-symbol last row. The seven numerical schemata and their admissible parameter ranges are in [Gate42.lean](proof/Gate42.lean).

## What Lean proves

| Theorem | Result |
| --- | --- |
| [CountingMachine.table_checked](proof/Numerical.lean) | State count, transition validity, one halt edge, accessibility and equivalence with derivation of code 2. The namespace is shared with the numerical compiler. |
| [Fiber.nonhalting_iff_model](proof/EndToEnd.lean) | Equivalence with existence of an abstract model. [FiberModel.lean](proof/FiberModel.lean) constructs a quotient and [FiberLogic.lean](proof/FiberLogic.lean) proves soundness. |
| [Fiber.nonhalting_implies_consistent_nf](proof/EndToEnd.lean) | The quotient yields consistency of pure NF. |
| [Fiber.nonhalting_of_surjection](proof/EndToEnd.lean) | [Surjection.lean](proof/Surjection.lean), [Filter.lean](proof/Filter.lean) and [FromSurjection.lean](proof/FromSurjection.lean) construct a model from NF + (S). |
| [Fiber.interpretation](proof/Interpretation.lean) | Nonhalting is equivalent to the existence of a FunctionNF model carrying the operations above with the following additional properties. |

For each $s$, some $d$ in its range has the property that

$$
D=\{z\in\operatorname{ran}(s): F_s(z)=d\}
$$

is a set and has an internal singleton graph. This is [selector_strong](proof/StrongFiber.lean). The fiber can be empty. If, for one $s$, **each** such fiber admits an internal injection from some iterated singleton image of $X$, then $X$ has a singleton graph by [of_covered](proof/FiberCover.lean). The number of iterations can depend on the fiber. The [earlier supplement](interpretation.log) covered the interpretation alone.

The [coverage theorem](proof/AllCovered.lean) proves this hypothesis for every $X$ admitting an injection into $TX$, using exactly four iterations. [The combined theorem](proof/FiniteMahlo146.lean) checks the complete chain from the table to both theories.

## Machine and verification

Accessibility here means reachability in the transition graph. State 0 is the start, labels 0 through 145 are working states, and 146 is the halt label. Each line of [machine.tm](machine.tm) gives the current state, read symbol, write symbol, motion and next state. The tape is two-way infinite and starts entirely zero.

[The full source build](full-replay.log) used Lean 4.35.0 and leanchecker with the pinned Mathlib dependencies already available. The printed endpoint axioms are `propext`, `Classical.choice` and `Quot.sound`. Lean also [checks the exact table and word](word.log) by definitional equality. [Serialize.lean](proof/Serialize.lean) compares the rendered table to the full file, including line endings. [CheckWord.lean](CheckWord.lean) compares the row order and every postfix symbol. The build checks that the table here is identical to the copy included by Lean.

The SHA-256 of the binary machine file is `d7b1e68d00d899b4bba215f6b0bef625ccdec6463f325dfd6881d779acfa6817`.

## Reproduce

Use Python 3.11 or newer, Lean 4.35.0, leanchecker and Lake. Run the following in this directory. Use an unused output directory each time. The full build obtains the pinned Mathlib sources and cache through Lake. The shared archive contains the formal theories and background lemmas. The script checks the archive manifest before substituting the eight [tower modules](tower/) and adding the [local proofs](proof/). The definitions of NF, CS and the Mahlo scheme are unchanged. The default target is `FiniteMahlo146`. Use `--target Verified146` for NF+CS alone. The [original logic replay](replay.log) is retained for reference.

```sh
sha256sum -c SHA256SUMS
python3 -B reproduce.py --jobs 2 --out build-full
```

With the pinned dependencies already on `LEAN_PATH`, add `--prepared`. For the [machine-to-program equivalence](numerical-replay.log) and file checks alone, use the following command without Mathlib.

```sh
python3 -B reproduce.py --target Numerical --jobs 2 --out build-numerical
```

After a full build, [check the additional equivalence and the table edit](extra-replay.log), then replay all 23 new or modified Lean modules with leanchecker. Use the same `--prepared` option if the dependencies are already on `LEAN_PATH`.

```sh
python3 -B check_extras.py build-full
```

The machine and reduction are by R. Gutin. The companion NF paper is by R. Gutin and E. Glazer. The construction and verification used AI assistance.
