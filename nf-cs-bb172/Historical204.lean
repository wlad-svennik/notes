import NFCSHistoricalChart
import Cantorian204Native
import HistoricalTableBinding

open Classical FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace NFCS

/-- The joint-witness table with 204 working states on its designated blank
start, against first-order derivability of falsum in full NF + CS. -/
theorem joint204_halts_iff_nfa_refutes :
    NF210.TM.Halts CS205.Table.machine CS205.Table.start ↔
      (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) := by
  constructor
  · intro halts
    apply SetTheory.complete.{0}
    intro V _ _ h
    letI : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙 := models_theory_iff.mpr
      fun σ hσ => models_theory_iff.mp h σ (Or.inl hσ)
    have c := models_theory_iff.mp h Axiom.cantorianSets (Or.inr rfl)
    have cs := Pure.chartCS_of_membershipCS (models_cantorianSets_iff.mp c)
    obtain ⟨N,appEq,kEq,_⟩ := Upper.normalized_full_chart V
    apply False.elim
    apply Cantorian204.runs_forever_of_normalized N _ halts
    rw [appEq,kEq]
    exact Pure.localLaw cs
  · intro h
    exact Cantorian204.halts_of_original_goal (Pure.original_numerical_goal_iff_nfa.mpr h)

#print axioms joint204_halts_iff_nfa_refutes
end NFCS
