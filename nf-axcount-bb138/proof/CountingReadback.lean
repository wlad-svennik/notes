import JJ203Range
import ArbitraryBooleanFNF
import FnCount
import NFUSupply

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace CompactAx
noncomputable section
open FNF FNF.CountSet
section Internal
variable {V : Type} [Tarski.Structure ℒλ V] [Tarski.Structure.Eq ℒλ V] [Nonempty V]
  [hV : V↓[ℒλ] ⊧* 𝗙𝗡𝗙]
theorem pure_of_counting (h : JensenNFU.Counting (Mem (M:=V))) :
    Entailment.Consistent 𝗡𝗙𝗖 := by
  let _ : SetStructure V := ⟨fun y x => Mem x y⟩
  have hU : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙𝗨𝗜 := Jensen.models_nfui_of_isNFU isNFU univInfinite
  have hC : V↓[ℒₛₑₜ] ⊧ SetTheory.Axiom.counting := models_counting_iff.mpr h
  have hA : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙𝗨𝗜𝗖 := models_theory_iff.mpr fun σ hσ => by
    rcases hσ with hσ | hσ
    · exact models_theory_iff.mp hU σ hσ
    · rw [show σ = SetTheory.Axiom.counting from hσ]
      exact hC
  exact consistent_nfc_of_consistent_nfuic (consistent_of_model 𝗡𝗙𝗨𝗜𝗖 V)
end Internal

theorem of_cancel {V : Type} [S : ArbitraryBoolean.Basis V] (F p : V)
    (cancel : ∀ x, S.app (S.app F (S.app F x)) p = S.app F x)
    (gap : ∃ t, (∃ v, S.app F v = t) ∧ ∀ x, (∃ a, S.app F a = x) → S.app F x ≠ t) :
    Entailment.Consistent 𝗡𝗙𝗖 := by
  let _ : Nonempty V := ⟨S.B⟩
  let _ : Tarski.Structure ℒλ V := ArbitraryBoolean.fnStructure
  let _ : Tarski.Structure.Eq ℒλ V := ⟨fun _ _ => Iff.rfl⟩
  let _ : V↓[ℒλ] ⊧* 𝗙𝗡𝗙 := ArbitraryBoolean.fnModel_models
  obtain ⟨d,_,strong,inj⟩ := FNF.JJ203.exists_strong_dedekind F p cancel gap
  exact pure_of_counting (counting_of_T (T_eq_of_strong_dedekind d strong inj))
#print axioms of_cancel
end
end CompactAx
