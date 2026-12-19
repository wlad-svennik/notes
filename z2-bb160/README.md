# Z₂ in 160 states

R. Gutin · 19 December 2026

The [binary machine](Z2_160.tm) starts on a blank tape in state 0 and halts exactly when full second-order arithmetic has a finite refutation. States 0 through 159 are working states. The only halt transition is `44 0 0 L 160`.

The [165-state construction](../z2-bb165/) used twelve rules. The [new proof](proof/) derives application congruence from a guarded diagonal and stores unary functions directly. This leaves ten rules and reduces the decoder from 72 states to 67. The remaining 93 states are unchanged in count.

| Program | Table | Lean theorem | Kernel replay |
| --- | --- | --- | --- |
| 179 postfix symbols | [Primary](Z2_160.tm) | [Verify160](proof/source/Verify160.lean) | [147 modules](proof/verification.log) |
| 178 postfix symbols | [Alternative](proof/variant178/source/machine.tm) | [Verify160](proof/variant178/source/Verify160.lean) | [147 modules](proof/variant178/verification.log) |

Both projects prove the equivalence from the literal transition table to a Boolean checker for finite refutations. The [packing bound](proof/packing/) applies to the chosen trees and sharing rules. The [search notes](proof/search/) explain why one 159-state trial fails. Global minimality remains open.

Download [both Lean projects](Z2_160_Lean.zip) or run `python3 build.py` separately in [proof](proof/) and [proof/variant178](proof/variant178/) with Lean 4.35.0 and its matching `leanchecker`. The projects use the same module names and need separate build directories.
