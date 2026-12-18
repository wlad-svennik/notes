# A 146-state machine for a combinatory logic with a fiber rule

R. Gutin · 18 December 2026

[The machine](machine.tm) halts from blank exactly when the seven-row program derives code 2. Equivalently, it runs forever exactly when the applicative theory below has a model. Lean verifies both characterizations, together with the bounds

$$
\text{a model of NF + (S)} \quad\Longrightarrow\quad
\text{nonhalting} \quad\Longrightarrow\quad \mathrm{Con}(\mathrm{NF}).
$$

Here (S) says that whenever there is an internal surjection from the singleton image of a set onto that set, its singleton graph exists. A bijection suffices for the hypothesis, so (S) implies CS. The converse consistency comparison and the full NF+CS calibration remain open. The verified NF+CS bound stays at 147.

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

is a set and has an internal singleton graph. This is [selector_strong](proof/StrongFiber.lean). The fiber can be empty. If, for one $s$, **each** such fiber admits an internal injection from some iterated singleton image of $X$, then $X$ has a singleton graph by [of_covered](proof/FiberCover.lean). The number of iterations can depend on the fiber. See the separate [supplement replay](interpretation.log).

Two steps would be needed for the proposed NF+CS argument. First, prove the coverage hypothesis for every Cantorian set in the interpreted model, or derive CS by another argument. Second, obtain a model sufficient for the upper direction from consistency of NF+CS. Neither step is assumed in the checked theorems. No finite Mahlo transfer is claimed here.

## Machine and verification

State 0 is the start, labels 0 through 145 are working states, and 146 is the halt label. Each line of [machine.tm](machine.tm) gives the current state, read symbol, write symbol, motion and next state. The tape is two-way infinite and starts entirely zero.

[The source build](replay.log) used Lean 4.35.0 and leanchecker with the pinned Mathlib dependencies already available. The printed endpoint axioms are `propext`, `Classical.choice` and `Quot.sound`. Lean also [checks the exact table and word](word.log) by definitional equality. [Serialize.lean](proof/Serialize.lean) compares the rendered table to the full file, including line endings. [CheckWord.lean](CheckWord.lean) compares the row order and every postfix symbol. The build checks that the table here is identical to the copy included by Lean.

The SHA-256 of the binary machine file is `d7b1e68d00d899b4bba215f6b0bef625ccdec6463f325dfd6881d779acfa6817`.

## Reproduce

Use Python 3.11 or newer, Lean 4.35.0, leanchecker and Lake. Run the following in this directory. Use an unused output directory each time. The full build obtains the pinned Mathlib sources and cache through Lake. The shared archive contains the formal theories and background lemmas.

```sh
sha256sum -c SHA256SUMS
python3 -B reproduce.py --jobs 3 --out build-full
```

With the pinned dependencies already on `LEAN_PATH`, add `--prepared`. For the machine-to-program equivalence and file checks alone, use the following command without Mathlib.

```sh
python3 -B reproduce.py --target Numerical --jobs 3 --out build-numerical
```

The machine and reduction are by R. Gutin. The companion NF paper is by R. Gutin and E. Glazer. The construction and verification used AI assistance.
