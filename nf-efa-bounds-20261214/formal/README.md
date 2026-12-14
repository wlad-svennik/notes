# Formal verification of the NF-family numerical transfers

**R. Gutin · 14 December 2026**

This supplement adds kernel-checked quantitative proofs for the published
**NF130, NF+AxCount141 and NF+CS149 machines**, and a direct syntactic transfer
from the earlier NF132 calculus to NF130. The new proofs use the original
literal tables, startup proofs and numerical execution semantics. Each release
is rebuilt in a separate environment so similarly named modules cannot be
silently exchanged between machines.

## Main results

For each machine, `NaturalCertificateBounds.physical_natural_certificate`
proves that a supplied blank-tape halt after `t` moves yields **one natural
number `code`**, accepted as a derivation of 2 by the total executable checker,
with the explicit bound

```
A(t) = 2*(B+t+1)+2
C(t) = (A(t) + A(t)^(5*(2^(t+2)-1)+1) + 1)^2
code ≤ C(t)
checkPacked code = some 2
```

Here `B` is the fixed sum-bound of the published machine's initial register
values. This is a closed elementary expression. The proof also gives
`nodes ≤ 2^(t+2)-1`, at most five serialized fields per node, and each field
at most `2*(B+t+1)+1`. The code includes its radix; the checker needs no
halting trace or outside encoding parameter. It decodes and parses the data,
verifies the actual retained axiom rows and positivity guards, and checks
both premises of every detachment.

The quantitative proof connects every layer. A physical halt after `t` moves
forces a packed-command halt within `t+1` commands. The one-command allowance
comes from the explicit borrowing instruction at the numerical entry. Proof
annotations survive the protected-bottom reset and the exceptional initial
payload. Each comparison joins at most two existing proof trees; therefore
`r` comparisons increase an initial budget `B` to `(B+1)*2^r-1`. Every
surviving command prefix also has each register bounded by `B+t+1`, where
`B` bounds the fixed entry registers.

For pure NF, the certificate can additionally be translated into the
**pinned contributor's actual NF132 calculus**, preserving its conclusion and
its exact number of proof nodes. Terms and formulas are translated separately.
Both recodings have the explicit elementary numerical majorant
`2^(32^(n+1))`; recursive traversal counts are bounded as well.

## Source map

| Module | Checked content |
|---|---|
| [CommandCertificateBounds](lean/CommandCertificateBounds.lean) | Finite derivation trees; quantitative `Safe` invariant; exact command transitions and comparison-count bound. |
| [PortCertificateBounds](lean/PortCertificateBounds.lean) | Actual cursor execution, protected bottoms, resets and initial payload; bounded extraction from `walk first k`. |
| [InstructionBounds](lean/InstructionBounds.lean) | Positive physical progress; physical time bounds the instruction count; all registers grow by at most one per instruction. |
| [PhysicalCertificateBounds](lean/PhysicalCertificateBounds.lean) | Literal startup and table connected to the command bound `k ≤ t+1`; bounded proof extraction and surviving-prefix register bounds. |
| [ReleaseCertificates](lean/ReleaseCertificates.lean) | Total certificate checker, soundness, completeness, structural serialization, and the finite-tree literal-halting endpoint. |
| [FieldBounds](lean/FieldBounds.lean) | Every certificate field is bounded by `2*(B+t+1)+1`, using actual completed command states. |
| [CertificateSerialization](lean/CertificateSerialization.lean) | Total prefix parser, exact roundtrip, checker soundness, and rejection of malformed or trailing data. |
| [RadixEncoding](lean/RadixEncoding.lean) | Terminated radix encoding/decoding roundtrip, explicit exponential code bound and pairing bound. |
| [NaturalCertificateBounds](lean/NaturalCertificateBounds.lean) | Single-number executable checker; literal halt yields an accepted code below the displayed `C(t)`. |
| [Recoding](lean/Recoding.lean) | Two syntactic translations between the old and new pure calculi; all guards, rows, detachment and target 2 preserved. |
| [Certificates](lean/Certificates.lean) | Executable old/new checkers and translators; successful checking and exact node counts preserved. |
| [Bounds](lean/Bounds.lean) | Explicit bounds on recoded numerical terms, formulas and traversal counts. |
| [NF132Original](lean/NF132Original.lean) | Pinned original NF132 source, with only its namespace renamed and a provenance header added. |
| [SourceBinding](lean/SourceBinding.lean) | Definitional equality of the source row lists and direct equivalence of the pinned NF132 and NF130 target derivability. |
| [NF130CommandCertificate](lean/NF130CommandCertificate.lean) | Literal NF130 halting produces successfully checked new and old certificates at the same node bound. |
| [Examples](lean/Examples.lean) | Kernel-evaluated examples covering translation and rejection of malformed certificates. |
| [FiniteSplitCertificate](lean/FiniteSplitCertificate.lean) | Explicit finite tester list, length bound, one uniform nested-relation definition, and preservation of positive equations. |
| [ExtensionAlgebra](lean/ExtensionAlgebra.lean) | Counting cancellation and gap; tester/H congruence; diagonal CS equation implies the local readback law, without witness congruence. |
| [FiniteTapeBounds](lean/FiniteTapeBounds.lean) | Each blank-tape binary ray is below `4^t`; absorbing halt, finite survival and the upper-bound/nonhalting implication. |
| [NumericalProofTransform](lean/NumericalProofTransform.lean) | Explicit composition of proof printers: a numerical upper-bound proof yields a refutation, once the stated proof-operation interface is supplied. |

## Reproduce

Use the standard **Lean 4.35.0** distribution with `lean` and `leanchecker`
on `PATH`, and Python 3.11 or later. No Mathlib installation is needed for
this supplement. Run from this directory in the repository:

```sh
python3 -B verify.py --out /absolute/fresh/build-directory --jobs 2
```

To replay the original full theory calibrations as well, add `--full-endpoints`.
This option also needs Lake from the same Lean distribution and downloads the
Mathlib revision pinned in each original archive. The default numerical and
certificate replay remains independent of Mathlib.

Optional flags:

```sh
python3 -B verify.py --out /absolute/fresh/nf130-build --release nf130 --jobs 2
python3 -B verify.py --out /absolute/fresh/build-directory --lean-bin /absolute/lean/bin
python3 -B verify.py --out /absolute/fresh/full-build --full-endpoints --jobs 2
```

The release choices are `nf130`, `axcount141`, `cs149`, or `all` (the default).
The output directory must be fresh. The driver checks the archive and source
hashes in [sources.json](sources.json), reconstructs each original numerical
proof, compiles the new endpoints, and runs `leanchecker` on every target.
It rejects admissions and unexpected axioms. Successful runs produce
`verification.json`, compilation logs and per-module kernel logs.

## Verification record

All three clean numerical-and-certificate builds passed with the standard
Lean 4.35.0 compiler and `leanchecker`. The
[JSON receipt](reports/verification.json) records the source identities,
literal-table hashes, 49 explicit module checks and theorem axiom reports.
The complete compilation closures contain 142 modules for NF130, 139 for
AxCount141 and 144 for CS149. All printed theorem dependencies are within
Lean's standard `propext`, `Classical.choice` and `Quot.sound`; the supplement
introduces no axioms and uses no `sorry` admissions.

| Release | Compilation | Module and axiom audit |
|---|---|---|
| NF130 | [build log](reports/nf130-numerical-build.log) | [kernel records](reports/nf130-module-audits.log) |
| AxCount141 | [build log](reports/axcount141-numerical-build.log) | [kernel records](reports/axcount141-module-audits.log) |
| CS149 | [build log](reports/cs149-numerical-build.log) | [kernel records](reports/cs149-module-audits.log) |

Additional replays of the original full theory calibrations passed for NF130
(277 source modules) and AxCount141 (352 source modules). The CS149 full archive
replay was interrupted after its last progress report of 450 out of 492 modules;
its final `EndToEnd` kernel check did not complete in that run. The numerical
and certificate checks in the table above passed for all three releases.

The [original-source audit and replay status](reports/original-endpoints.json)
records source identities, original calibration names and each run's outcome.

- [NF130 full theory replay — passed](reports/nf130-full-theory-build.log).
- [AxCount141 full theory replay — passed](reports/axcount141-full-theory-build.log).
- [CS149 full theory replay — interrupted](reports/cs149-full-theory-build.log).

## Relation to the numerical-independence paper

The earlier [11 December numerical-bound paper](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/December-11-bounds.md)
uses written arithmetic proofs supported by mechanical checks. This supplement
adds formal proofs of the numerical and algebraic components used by the
[current transfer paper](../NF_EFA_numerical_bounds.md).

**Exact scope:** these are Lean kernel theorems about the machines, syntax and
specified algebraic structures. A complete object-language EFA theorem also
requires the ordinary NF-family proof banks and their uniform arithmetic
translations. The interface in
`NumericalProofTransform` records those proof-printer obligations explicitly;
it is a checked composition theorem, not an instantiated EFA proof for the
three theories. The written paper additionally gives a conditional 149-state
bound for the finite Mahlo scheme under Con(NF+CS), using the elementary lower
refutation translation explained in §7.1. The bound under the Mahlo scheme's
own consistency assumption remains 180.

The new formal supplement was developed with AI assistance. Original machine,
interpretation and contributor source credits are preserved in the archived
releases and pinned sources. The NF paper is by **R. Gutin and E. Glazer**.
