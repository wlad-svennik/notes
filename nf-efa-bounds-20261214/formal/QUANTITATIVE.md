# Quantitative certificate extraction

R. Gutin · 14 December 2026

The command and physical extraction modules compile against each release's
own numerical development (NF130, AxCount141, CS149). `FieldBounds` then
bounds every stored number, and the serialization modules produce one
natural-number certificate with an explicit elementary bound. The additional
NF130 bridge `NF130CommandCertificate` uses the pure recoding checker.

## Finite-tree extraction theorem

For the literal table in the release being built:

```
ReleaseCertificates.physical_checked (t : Nat)
  (halt : (Boot.run t Wall.blank).q = Wall.terminal) :
  ∃ d : Certificate, d.check = some 2 ∧
    d.nodes ≤ 2 ^ (t+2) - 1 ∧
    d.fields.length ≤ 5 * (2 ^ (t+2) - 1)
```

`Certificate` is a finite tree with numerical fields. Its total executable
checker validates the positive row parameter, membership in the *actual*
release's retained row list, and both premises of every detachment.
`Certificate.check_sound` and `generated_iff_checked` prove soundness and
completeness relative to `Gate42.Generated`.

## Proof chain

1. `CommandCertificateBounds.good_step` equips every usable stack, cache and
   top value with a finite derivation or a counted wrapper around one. A row
   costs one proof node. An AX or MAN command preserves the maximum proof
   budget. A MODE command can join two earlier trees and adds one node;
   hence the recurrence is `B ↦ 2*B+1`.
2. `good_run` solves the recurrence exactly: after `r` MODE commands, the
   budget is `(B+1)*2^r-1`. `BoundedSafe.even` ensures an even observed 2 is
   a genuine proof and cannot be a wrapper.
3. `PortCertificateBounds.advance_good` follows the exact `Port133.advance`
   transition. `Carry133.transported` handles the protected bottom and the
   reset before it is used as a proof. Fresh epochs have only seed proofs.
   `frame_certificate` handles the exceptional initial payload one observed
   command at a time, using its checked exclusion of 2. Thus
   `first_certificate` applies to the actual `Port133.first`, including
   initialization and every subsequent reset.
4. `PhysicalCertificateBounds.physical_to_graph` uses the literal startup,
   seven-to-eight-register installation and `Wall.hit_within` to obtain a
   register-program halt after at most `t+1` instructions from the ordinary
   logical entry. The one-instruction allowance is the explicit borrowing
   instruction `spend_once`.
5. The original checked `Micro.reflect_bound` gives an actual packed command
   trace of length at most that instruction count. Consequently
   `physical_certificate` produces a finite derivation of 2 with at most
   `2^(t+2)-1` nodes. `ReleaseCertificates.erase` turns it into ordinary
   checker input without changing its node count.

The additional theorem `physical_prefix_register_bound` states that every
surviving packed-command prefix has each underlying register bounded by
`B+t+1`, whenever the fixed initial registers are bounded by `B`. Its proof
uses the original `Micro.prefix_live`, positivity of completed instructions,
and `Wall.register_bound`. It excludes counting an uncompleted future command.

## Pure NF recoding endpoint

`NF130CommandCertificate.physical_old_checked` takes the same literal NF130
halting trace and returns a certificate accepted by the old pure calculus
checker, still with at most `2^(t+2)-1` nodes. The backward recoding preserves
all guards, the target 2, and the exact number of proof nodes.

## Completed numerical encoding

[FieldBounds](lean/FieldBounds.lean) proves that every number in the selected
certificate is at most `2*(B+t+1)+1`, where B is the fixed bound on the
published entry registers. [CertificateSerialization](lean/CertificateSerialization.lean)
proves exact parsing and checker roundtrip; [RadixEncoding](lean/RadixEncoding.lean)
proves numerical encoding roundtrip and its size bound. Their composition in
[NaturalCertificateBounds](lean/NaturalCertificateBounds.lean) gives

```
A(t) = 2*(B+t+1)+2
C(t) = (A(t) + A(t)^(5*(2^(t+2)-1)+1) + 1)^2
```

A literal t-step halt yields `code ≤ C(t)` with `checkPacked code = some 2`.
The code contains its radix, so the checker needs only that one natural
number. See the [package scope statement](README.md#relation-to-the-numerical-independence-paper)
for the distinction between these numerical theorems and the ordinary
NF-family proof banks used in the EFA argument.

## Validation

Lean 4.35.0 compiled each shared source against all three original release
module graphs, with each release in its own import directory. `leanchecker`
accepted the extraction, field-bound, parser and natural-code endpoints in
all three environments. It also accepted
`NF130CommandCertificate` in the pure NF environment. Endpoint axiom reports
contain only `propext`, `Classical.choice`, and `Quot.sound`; checker soundness
and the certificate erasure use only `propext` and `Quot.sound`. There are no
new axioms, admissions, or unproved theorem placeholders.
