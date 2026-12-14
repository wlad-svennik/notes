# Physical-time bounds on every certificate field

**R. Gutin — 14 December 2026**

`FieldBounds.lean` is one source file replayed unchanged against the exact
NF130, NF+AxCount141 and NF+CS149 releases. All three compilations and
independent `leanchecker` replays passed with Lean 4.35.0. The principal
theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

The endpoint `FieldBounds.physical_checked` proves that a literal blank-tape
halt at time t supplies an executable, accepted finite certificate d with:

- `d.check = some 2`;
- `d.nodes ≤ 2^(t+2)-1`;
- `d.fields.length ≤ 5*(2^(t+2)-1)`;
- every number in `d.fields` is at most `2*(initialBound+t+1)+1`.

`initialBound` is the fixed closed natural number

```
Port133.first.r.t + Port133.first.r.l + Port133.first.r.h +
Port133.first.r.p + Port133.first.w + 1
```

It depends solely on the published release's startup, not on t or on any
proof supplied to the checker. `initial_bound` verifies the bound on each
physical register; `initialBound_positive` verifies positivity.

## Why the field bound follows

The proof annotates each live formula with a finite derivation tree, its
node budget, and a bound on every numerical field already stored in that
tree. Runtime headers remain annotations and do not become inference rules.
A matching header removes a wrapper; a genuine detachment builds one node
with its two already checked subtrees.

The register bound from `InstructionBounds` applies at all live command
boundaries, through `physical_prefix_register_bound`. Let M be that common
bound. At an AX instruction the rank and parameter increment are decoded
from the cursor, so each is at most M. A row's parameters are therefore at
most `2*M+1`. Every emitted row is either the successor state's cache or a
member of its stack. The stack encoding dominates every list member, so
the row conclusion is also bounded by M. AX does not reset prematurely;
the exact protected-bottom transport identity proves the claimed successor.
This uses the actual successor registers, rather than estimating an arbitrary
postfix expression independently of the supplied trace.

In MODE the explicit antecedent is the current top, and the explicit
consequent is the current parameter plus the decoded increment. They are at
most M and 2M, respectively. MAN only moves existing proof annotations.
The reset starts a new seed epoch. The exceptional initial payload is
processed using the original `Firn133` lemmas before entering the ordinary
invariant. The first true detector is selected so that every earlier
boundary has the required live-prefix register bound.

Together these facts bound the number of records and every written value
in the certificate. [NaturalCertificateBounds](lean/NaturalCertificateBounds.lean)
now composes this theorem with the verified parser and radix encoding to
produce one accepted natural-number certificate below an explicit elementary
bound. The [package scope statement](README.md#relation-to-the-numerical-independence-paper)
describes the ordinary target-theory proof-bank layer.

## Build placement

Compile after the release-specific `ReleaseCertificates.lean` and its
updated `PhysicalCertificateBounds.lean`. The parent package builds these
against each release's own literal table. This generic module does not
import the NF130-only recoding modules.
