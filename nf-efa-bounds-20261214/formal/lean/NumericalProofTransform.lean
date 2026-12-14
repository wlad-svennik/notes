import FiniteTapeBounds
/-! R. Gutin, 14 December 2026.
Checked composition of proof printers. Interface fields are explicit
obligations, not assertions that NF proof banks have been constructed. -/
namespace NumericalProofTransform
open NFCS.Binary NumericalBounds
structure ProofOperations where
  Prf : Nat → Nat → Prop
  bottom : Nat
  consistency : Nat
  diagonal : Nat
  imp : Nat → Nat → Nat
  box : Nat → Nat
  mp : Nat → Nat → Nat
  mp_ok : ∀ {p q a b}, Prf p (imp a b) → Prf q a → Prf (mp p q) b
  certify : Nat → Nat → Nat
  certify_ok : ∀ {p a}, Prf p a → Prf (certify p a) (box a)
  conToG : Nat
  gToNeg : Nat
  conToG_ok : Prf conToG (imp consistency diagonal)
  gToNeg_ok : Prf gToNeg (imp diagonal (imp (box diagonal) bottom))
namespace ProofOperations
def refuteConsistency (P : ProofOperations) (p : Nat) :=
  let d := P.mp P.conToG p
  P.mp (P.mp P.gToNeg d) (P.certify d P.diagonal)
theorem refuteConsistency_ok (P : ProofOperations) {p : Nat}
    (h : P.Prf p P.consistency) : P.Prf (P.refuteConsistency p) P.bottom := by
  have hd := P.mp_ok P.conToG_ok h
  exact P.mp_ok (P.mp_ok P.gToNeg_ok hd) (P.certify_ok hd)
def Consistent (P : ProofOperations) := ∀ p, ¬ P.Prf p P.bottom
end ProofOperations
structure NumericalInputs (P : ProofOperations) (M : Table) where
  upperFormula : Nat → Nat
  survivalFormula : Nat → Nat
  nonhaltingFormula : Nat
  survivalProof : Nat → Nat
  survivalProof_ok : ∀ b, survives M b = true →
    P.Prf (survivalProof b) (survivalFormula b)
  upperSurvivalProof : Nat → Nat
  upperSurvivalProof_ok : ∀ b, P.Prf (upperSurvivalProof b)
    (P.imp (upperFormula b) (P.imp (survivalFormula b) nonhaltingFormula))
  innerProof : Nat
  innerProof_ok : P.Prf innerProof (P.imp nonhaltingFormula P.consistency)
  haltRefutation : Nat → Nat
  haltRefutation_ok : ∀ b, survives M b = false → P.Prf (haltRefutation b) P.bottom
def consistencyFromBound (P : ProofOperations) (M : Table)
    (I : NumericalInputs P M) (b p : Nat) :=
  P.mp I.innerProof (P.mp (P.mp (I.upperSurvivalProof b) p) (I.survivalProof b))
theorem consistencyFromBound_ok (P : ProofOperations) (M : Table)
    (I : NumericalInputs P M) {b p : Nat}
    (bound : P.Prf p (I.upperFormula b)) (alive : survives M b = true) :
    P.Prf (consistencyFromBound P M I b p) P.consistency := by
  exact P.mp_ok I.innerProof_ok
    (P.mp_ok (P.mp_ok (I.upperSurvivalProof_ok b) bound) (I.survivalProof_ok b alive))
def refuteUpper (P : ProofOperations) (M : Table)
    (I : NumericalInputs P M) (b p : Nat) :=
  if survives M b then P.refuteConsistency (consistencyFromBound P M I b p)
  else I.haltRefutation b
theorem refuteUpper_ok (P : ProofOperations) (M : Table)
    (I : NumericalInputs P M) {b p : Nat} (bound : P.Prf p (I.upperFormula b)) :
    P.Prf (refuteUpper P M I b p) P.bottom := by
  cases alive : survives M b with
  | false => simpa [refuteUpper, alive] using I.haltRefutation_ok b alive
  | true => simpa [refuteUpper, alive] using
      P.refuteConsistency_ok (consistencyFromBound_ok P M I bound alive)
theorem no_numerical_proof (P : ProofOperations) (M : Table)
    (I : NumericalInputs P M) (consistent : P.Consistent) :
    ∀ b p, ¬ P.Prf p (I.upperFormula b) := by
  intro b p h
  exact consistent _ (refuteUpper_ok P M I h)
#print axioms ProofOperations.refuteConsistency_ok
#print axioms refuteUpper_ok
#print axioms no_numerical_proof
end NumericalProofTransform
