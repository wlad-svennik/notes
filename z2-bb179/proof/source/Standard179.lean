import EndToEnd

/- Independent corollary in the stronger Lean metatheory.
   No appeal to this model occurs in EndToEnd.lean. -/
namespace Z179
open NFCS.Binary

def standard : Second.Structure where
  N := Nat
  S := Nat → Prop
  z := 0
  s := Nat.succ
  add := Nat.add
  mul := Nat.mul
  mem := fun n X => X n

theorem standard_model : standard.Z2 where
  inhabited := ⟨fun _ => False⟩
  ne := Nat.succ_ne_zero
  inj := fun _ _ => Nat.succ.inj
  add0 := Nat.add_zero
  addS := Nat.add_succ
  mul0 := Nat.mul_zero
  mulS := Nat.mul_succ
  induction := fun X b s => Nat.rec (motive:=X) b s
  comprehension := fun p v t => ⟨fun x => standard.holds p (Second.push x v) t,fun _ => Iff.rfl⟩

theorem never_halts : ¬Halts compact ⟨0,0,0⟩ :=
  nonhalting_iff_model.mpr ⟨standard,standard_model⟩

theorem never_reaches_179 (t : Nat) : (run compact t ⟨0,0,0⟩).q ≠ 179 :=
  fun e => never_halts ⟨t,e.trans count.symm⟩

#print axioms never_halts
#print axioms never_reaches_179
end Z179
