import Serialize
import Lower
import BuildChart
import Chart
import CountingReadback
import WeakCalibration

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFFn NFFn.NF188Finite
namespace CompactCount
noncomputable section
variable {V : Type} [SetStructure V] [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]
theorem upper (hc : JensenNFU.Counting (fun x y : V => x ∈ y)) : ¬Gate42.Generated 2 := by
  obtain ⟨a₀,h₀,_,_⟩ := oldAlgebra (Classical.arbitrary V)
  obtain ⟨a,ha,hk,hn⟩ := oldAlgebra a₀.e
  have ne : a.n = a.e := by
    rw [hn]
    apply a.ext
    intro x
    rw [a.identity,ha,← h₀,a₀.identity]
  obtain ⟨N⟩ := field hc
  obtain ⟨b,J,F,fix,dist,extract,_,fj,can⟩ := make a ha hk ne N
  exact Chart.upper b J F fix dist extract fj can

theorem refute (h : Gate42.Generated 2) : 𝗡𝗙𝗖 ⊢ (⊥ : Sentence ℒₛₑₜ) := by
  apply SetTheory.complete.{0}
  intro V _ _ m
  let _ : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙 :=
    models_theory_iff.mpr fun σ hσ => models_theory_iff.mp m σ (Or.inl hσ)
  have hc := models_theory_iff.mp m Axiom.counting (Or.inr rfl)
  exact False.elim (upper (models_counting_iff.mp hc) h)

end
end CompactCount

#print axioms CompactCount.refute

namespace CountingMachine
open NFCS.Binary
noncomputable section

theorem consistent (h : ¬Gate42.Generated 2) : Entailment.Consistent 𝗡𝗙𝗖 := by
  obtain ⟨w,z,F,D,readback,gap⟩ := NewCount.lower h
  let V := w.cong.Space
  let m := w.cong.model w.laws
  let e := w.cong.pass w.laws
  let S : NF188.Relabel.Basis V :=
    ⟨m.f,m.k,m.b,e.k,fun u v x => e.b x u v,fun h => Rising.extensional e h⟩
  let a := Rising.eye m
  let W := Rising.W m a (Rising.K m a)
  let J := Rising.T m a a
  have checks := w.cong.calibrated w.laws w.sep z
  let : ArbitraryBoolean.Basis V := NF196.Weak.weakBasis S W J checks.1 checks.2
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
    compact.states = 134 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙𝗖 ⊢ (⊥ : Sentence ℒₛₑₜ))) :=
  ⟨NFCS.Binary.count, NFCS.Binary.valid, single_stop, all_accessible,
    blank_halts_iff_counting_refutes⟩

/-- Byte-exact machine file, graph checks and both first-order equivalences. -/
theorem file134 :
    render compact = (include_str "machine.tm") ∧
    compact.states = 134 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙𝗖 ⊢ (⊥ : Sentence ℒₛₑₜ))) ∧
    ((¬ Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗡𝗙𝗖) :=
  ⟨render_exact,checked_machine.1,checked_machine.2.1,checked_machine.2.2.1,
    checked_machine.2.2.2.1,blank_halts_iff_counting_refutes,blank_nonhalting_iff_consistent⟩

#check blank_halts_iff_counting_refutes
#check blank_nonhalting_iff_consistent
#print axioms file134
#print axioms NFCS.Binary.render_exact
#print axioms Published.file_matches
#print axioms calibration
#print axioms blank_halts_iff_counting_refutes
#print axioms checked_machine
#print axioms blank_nonhalting_iff_consistent
end
end CountingMachine
