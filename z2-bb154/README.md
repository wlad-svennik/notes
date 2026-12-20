# Z₂ in 154 states

R. Gutin · 20 December 2026

The [154-state binary machine](Z2_154.tm) halts on a blank tape if and only if full two-sorted second-order arithmetic (Z₂) has a finite refutation.

[Z154.end_to_end](proof/source/Verify154.lean) connects the literal text of all 308 transitions to the [Boolean refutation checker](proof/source/Certificate154.lean). The working states are 0 through 153. The single halt edge is `44 0 0 L 154`.

### The saving

The [155-state machine](../z2-bb155/) and this one have exactly the same ten rules in the same order. Changing the grouping of the four-symbol header `ZC*+` lets the header and a program fragment share state 153. [Lean verifies the four possible paths](proof/source/Relay154.lean). The decoder now uses 61 states alongside 93 retained states. The [packing proof](proof/packing/) establishes the minimum for these particular trees under the stated sharing rule. Global minimality is open.

[Explanation and reproduction instructions](proof/) · [Logical proof](proof/Transfer.md) · [Lean archive](Z2_154_Lean.zip) · [Kernel replay](proof/verification.log) · [Mutation tests](proof/negative.log) · [Search](proof/search/)
