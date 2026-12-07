import NFUAutCant
import NFUCantorInterp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# If `𝗭𝗙𝗖𝗠` is consistent, so is NFU + Infinity + the Axiom of Cantorian Sets

* `models_nfuia_of_autData`: a model of `𝗭𝗙𝗖` with an `AutData` gives a model of `𝗡𝗙𝗨𝗜𝗔`
  (`AutData.isNFU`, `AutData.univInfinite`, `AutData.cantorianSets`).
* **`consistent_nfuia_of_consistent_zfcm`**. A consistent theory has a model (completeness).
  From a model of `𝗭𝗙𝗖𝗠`: a model of `𝗭𝗙𝗖` with one cardinal that is `k`-Mahlo for every `k`
  (`exists_mahlo_all`, an ultrapower); a model of `𝗭𝗙𝗖` with an automorphism
  (`exists_autData`, the hull of indiscernibles in an ultrapower); the model of `𝗡𝗙𝗨𝗜𝗔`.
* **`consistent_nfa_iff_consistent_zfcm`**: with the interpretations of `CantorMahlo.lean` and
  `NFUCantorInterp.lean`, the theories `𝗡𝗙𝗔`, `𝗡𝗙𝗨𝗜𝗔` and `𝗭𝗙𝗖𝗠` are equiconsistent.
-/

namespace FFL.FirstOrder.SetTheory

open Semiformula JensenNFU

/-- **A model of `𝗭𝗙𝗖` with an automorphism gives a model of `𝗡𝗙𝗨𝗜𝗔`.** -/
theorem models_nfuia_of_autData {N : Type} [SetStructure N] [Nonempty N]
    (hN : N↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖) (A : MH.AutData N) :
    ∃ (U : Type) (_ : SetStructure U) (_ : Nonempty U), U↓[ℒₛₑₜ] ⊧* 𝗡𝗙𝗨𝗜𝗔 := by
  have hZF : N↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    models_theory_iff.mpr fun σ hσ => models_theory_iff.mp hN σ (Or.inl hσ)
  have : N↓[ℒₛₑₜ] ⊧* 𝗠 := models_m_of_zf hZF
  have F := fullZF_of_models hZF
  have hac := ac_of_models hN
  let _ : SetStructure A.U := ⟨fun y x => A.memU x y⟩
  have hne : Nonempty A.U := ⟨⟨A.ea, A.p1 A.ea fun z hz => hz⟩⟩
  have h1 : A.U↓[ℒₛₑₜ] ⊧* 𝗡𝗙𝗨𝗜 :=
    Jensen.models_nfui_of_isNFU (A.isNFU F) (A.univInfinite F)
  have h2 : A.U↓[ℒₛₑₜ] ⊧ Axiom.cantorianSets :=
    models_cantorianSets_iff.mpr (A.cantorianSets F hac)
  refine ⟨A.U, inferInstance, hne, models_theory_iff.mpr fun σ hσ => ?_⟩
  rcases hσ with hσ | hσ
  · exact models_theory_iff.mp h1 σ hσ
  · rw [show σ = Axiom.cantorianSets from hσ]
    exact h2

/-- **If `𝗭𝗙𝗖𝗠` is consistent, then NFU + Infinity + the Axiom of Cantorian Sets is
consistent.** -/
theorem consistent_nfuia_of_consistent_zfcm (h : Entailment.Consistent 𝗭𝗙𝗖𝗠) :
    Entailment.Consistent 𝗡𝗙𝗨𝗜𝗔 := by
  have hex : ∃ (M : Type) (_ : SetStructure M) (_ : Nonempty M), M↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖𝗠 := by
    by_contra hno
    have hbot : 𝗭𝗙𝗖𝗠 ⊢ (⊥ : Sentence ℒₛₑₜ) :=
      SetTheory.complete.{0} 𝗭𝗙𝗖𝗠 ⊥ fun M _ _ hM =>
        absurd ⟨M, inferInstance, inferInstance, hM⟩ hno
    exact Entailment.not_consistent_iff_inconsistent.mpr
      (Entailment.inconsistent_of_provable hbot) h
  obtain ⟨M₀, _, _, hM₀⟩ := hex
  obtain ⟨M, _, _, hM, κ, hκ⟩ := exists_mahlo_all hM₀
  obtain ⟨N, _, _, hN, ⟨A⟩⟩ := exists_autData hM hκ
  obtain ⟨U, _, _, hU⟩ := models_nfuia_of_autData hN A
  exact consistent_of_model 𝗡𝗙𝗨𝗜𝗔 U

/-- **NFU + Infinity + the Axiom of Cantorian Sets is consistent iff `𝗭𝗙𝗖𝗠` is.** -/
theorem consistent_nfuia_iff_consistent_zfcm :
    Entailment.Consistent 𝗡𝗙𝗨𝗜𝗔 ↔ Entailment.Consistent 𝗭𝗙𝗖𝗠 :=
  ⟨fun h => consistent_zfcm_of_consistent_nfa (consistent_nfa_of_consistent_nfuia h),
    consistent_nfuia_of_consistent_zfcm⟩

/-- **NF + the Axiom of Cantorian Sets is consistent iff `𝗭𝗙𝗖𝗠` is.** -/
theorem consistent_nfa_iff_consistent_zfcm :
    Entailment.Consistent 𝗡𝗙𝗔 ↔ Entailment.Consistent 𝗭𝗙𝗖𝗠 :=
  ⟨consistent_zfcm_of_consistent_nfa,
    fun h => consistent_nfa_of_consistent_nfuia (consistent_nfuia_of_consistent_zfcm h)⟩

end FFL.FirstOrder.SetTheory
