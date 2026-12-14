import NF132Original
import Bounds

/-! Binds the recoding's source to the pinned contributor's actual
NF132 source. `NF132Original` is the original module with its namespace
renamed; no definitions, guards or proofs have been modified. -/
namespace NF130Transfer

theorem original_kept (a b c) : NF132Original.kept a b c = Old.kept a b c := rfl

theorem original_generated_iff (z) : NF132Original.Generated z ↔ Old.Generated z := by
  constructor
  · intro h
    induction h with
    | zero => exact Old.Generated.zero
    | row a b c n hp hq => exact Old.Generated.row a b c n hp hq
    | det _ _ hi ha => exact Old.Generated.det hi ha
  · intro h
    induction h with
    | zero => exact NF132Original.Generated.zero
    | row a b c n hp hq => exact NF132Original.Generated.row a b c n hp hq
    | det _ _ hi ha => exact NF132Original.Generated.det hi ha

/-- Direct syntactic transfer from the contributor's pinned NF132 calculus
 to the released NF130 calculus. -/
theorem nf132_nf130_target_iff :
    NF132Original.Generated 2 ↔ Gate42.Generated 2 :=
  (original_generated_iff 2).trans generated_two_iff

/-- A valid new-machine proof certificate can be translated into the
pinned old calculus, without invoking a model-existence theorem. -/
theorem nf130_certificate_to_nf132 {d}
    (h : Certificate.check true d = some 2) : NF132Original.Generated 2 :=
  nf132_nf130_target_iff.mpr (Certificate.new_sound h)

#print axioms original_generated_iff
#print axioms nf132_nf130_target_iff
#print axioms nf130_certificate_to_nf132
end NF130Transfer
