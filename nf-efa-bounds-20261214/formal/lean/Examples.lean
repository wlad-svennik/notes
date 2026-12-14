import Bounds

/-! Small executable regressions for the certificate checker. -/
namespace NF130Transfer
open CountUp (I E)
open Certificate

-- An implication is translated as a formula, not as a witness term.
example : formula false (E 2 2) = E 2 2 := by
  rw [formula_E, formula_two]
example : Gate42.recode false (E 2 2) ≠ E 2 2 := by
  rw [Gate42.forward 2 2 (by decide)]
  have h : Gate42.recode false 2 = 2 := by
    change Gate42.recode false (I 0 1) = I 0 1
    rw [Gate42.recode_I, Gate42.recode_zero, Gate42.recode_one]
  rw [h]
  decide

-- The zero guard must be rejected, even when the supplied row matches.
example : check true (.row 0 0 0 (Gate42.rK 0 0 0)) = none := by decide
example : check false (.row 0 0 0 (Gate42.rK 0 0 0)) = none := by decide

-- A valid F row can detach against the seed.
def smallProof : Certificate :=
  .det 0 (I (I 0 1) (I 0 1)) (.row 0 0 1 (Gate42.rF 0 0 1)) .zero
example : check false smallProof = some (I (I 0 1) (I 0 1)) := by decide
example : check true smallProof = some (I (I 0 1) (I 0 1)) := by decide

-- Changing the stated consequent does not turn the proof into a refutation.
example : check true
  (.det 0 2 (.row 0 0 1 (Gate42.rF 0 0 1)) .zero) = none := by decide

-- Seed alone is not an implication.
example : check true (.det 0 2 .zero .zero) = none := by decide

end NF130Transfer
