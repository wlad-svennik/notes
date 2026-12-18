import Numerical
import KPure
import CountingReadback
import WeakCalibration

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace CountingMachine
open NFCS.Binary
noncomputable section

theorem consistent (h : ¬Gate42.Generated 2) : Entailment.Consistent 𝗡𝗙𝗖 := by
  obtain ⟨w,z,F,D,readback,gap⟩ := AxCode.lower h
  let V := w.cong.Space
  let m := w.cong.model w.laws
  let e := w.cong.pass w.laws
  let S : NF188.Relabel.Basis V :=
    ⟨m.f,m.k,m.b,e.k,fun u v x => e.b x u v,fun h => Rising.extensional e h⟩
  let a := Rising.eye m
  let W := Rising.W m a (Rising.K m a)
  let J := Rising.T m a a
  have checks := w.cong.calibrated w.laws w.sep z
  letI : ArbitraryBoolean.Basis V := NF196.Weak.weakBasis S W J checks.1 checks.2
  exact CompactAx.of_cancel F D readback gap

theorem calibration : Gate42.Generated 2 ↔ (𝗡𝗙𝗖 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  ⟨CompactCount.refute,fun h => Classical.byContradiction fun hn =>
    Entailment.consistent_iff_unprovable_bot.mp (consistent hn) h⟩

theorem blank_halts_iff_counting_refutes :
    Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙𝗖 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  table_checked.2.2.2.2.trans calibration

theorem blank_nonhalting_iff_consistent :
    (¬ Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗡𝗙𝗖 :=
  (not_congr blank_halts_iff_counting_refutes).trans
    Entailment.consistent_iff_unprovable_bot.symm

theorem checked_machine :
    compact.states = 138 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙𝗖 ⊢ (⊥ : Sentence ℒₛₑₜ))) :=
  ⟨NFCS.Binary.count, NFCS.Binary.valid, single_stop, all_accessible,
    blank_halts_iff_counting_refutes⟩

#print axioms Published.file_matches
#print axioms calibration
#print axioms checked_machine
#print axioms blank_nonhalting_iff_consistent
end
end CountingMachine
