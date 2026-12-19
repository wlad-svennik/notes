# A 159-state machine for second-order arithmetic

R. Gutin · 19 December 2026

Starting on a blank tape, this two-symbol Turing machine halts exactly when full two-sorted second-order arithmetic $Z_2$ has a finite refutation. The [end-to-end Lean theorem](proof/source/Verify159.lean) connects the literal 318 transitions to the Boolean refutation checker. The proof uses Henkin semantics with full induction and impredicative comprehension.

[Transition table](Z2_159.tm) · [Lean project](proof/) · [Download the archive](Z2_159_Lean.zip) · [Kernel replay](proof/verification.log)

## Where the state went

The [previous 160-state machine](../z2-bb160/) reserved the name $[0,1]$ for projection. The new projection uses the existing reader with a special key. The raw name 2 provides this key. In the interpretation built from a model it denotes zero, which distinguishes projection from the diagonal test and graph lookup.

This frees $[0,1]$ for the quantifier of function 0. Replacing $[0,a+2]$ by $[0,a+1]$ saves two increments, one in each quantifier rule. The new projection costs one extra symbol. The [ten rules](proof/README.md) now occupy 178 postfix symbols. A new [decoder layout](proof/decoder/) fits the program and header into 65 states. One comparison and 93 other states give 159.

## Checking the result

Extract the archive and run the following commands inside its directory with Lean 4.35.0 and Python 3.9 or later.

```sh
sha256sum -c SHA256SUMS
python3 build.py
python3 negative.py
python3 -B packing/check.py
(cd decoder && python3 -B replay.py)
```

All 147 modules passed kernel replay. The [negative controls](proof/negative.log) change one write bit and one program symbol in separate runs. Lean rejected each change. The only axioms reported for the main theorem are `propext`, `Classical.choice` and `Quot.sound`.

## The 158-state target

The [packing theorem](proof/packing/) proves that 66 decoder states are necessary for these two fixed trees under the specified sharing and comparison rules. It leaves other implementations open.

A [158-state trial](proof/search/) passes all 3,480 controller phases from the initialized checkpoint. On a blank tape, however, it enters a 22-step loop that translates the head ten cells left on each repetition. The [Lean proof](proof/search/Drift.lean) shows that the trial never reaches the initialized tape. The release table above includes the separate comparison state and reaches its checkpoint after 431,118 steps.
