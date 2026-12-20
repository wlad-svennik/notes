# Z₂ in 155 states

R. Gutin · 19 December 2026

The [154-state successor](../z2-bb154/) keeps all ten rules and shares an additional decoder state.

The [155-state binary machine](Z2_155.tm) halts on a blank tape if and only if full two-sorted second-order arithmetic (Z₂) has a finite refutation.

[Z155.end_to_end](proof/source/Verify155.lean) connects the exact text of all 310 transitions to the [Boolean refutation checker](proof/source/Certificate155.lean). The 155 working states are numbered 0 through 154. The separate halt label is 155.

The [previous machine](../z2-bb158/) used 93 retained states and a 65-state decoder. Changing the ten rules and their order shortened the program from 177 symbols to 176. The [new layout](proof/decoder/selected.layout) fits a 62-state decoder alongside the same 93 retained states. The [packing proof](proof/packing/) establishes optimality only for the selected trees under the specified sharing rule.

[Rules and reproduction instructions](proof/) · [Proof guide](proof/Transfer.md) · [Lean archive](Z2_155_Lean.zip) · [Kernel replay](proof/verification.log) · [Mutation tests](proof/negative.log) · [Search](proof/search/)
