# Z₂ in 158 states

R. Gutin · 19 December 2026

A [155-state successor](../z2-bb155/) now has a complete Lean verification.

The [158-state binary machine](Z2_158.tm) halts on a blank tape if and only if full two-sorted second-order arithmetic has a finite refutation.

[Z158.end_to_end](proof/source/Verify158.lean) connects the literal text of all 316 transitions to an [executable refutation checker](proof/source/Certificate158.lean). The machine and its 177-symbol program are unchanged from the candidate. The [new proof](proof/Transfer.md) supplies the missing direction from refutation to halting.

[Ten rules and reproduction instructions](proof/) · [Lean archive](Z2_158_Lean.zip) · [Kernel replay](proof/verification.log) · [Mutation tests](proof/negative.log) · [Previous 159-state machine](../z2-bb159/)
