import NFUCantorInterp
import InjectionRule146

/-! Extract the quotient of the term algebra on the partition cut.
Only the internal model is needed. No standardness of the arithmetic of the host
and no progression from external finite assignments by compactness is assumed. -/
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace Fiber
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def InjectionNF : Prop :=
  ∃ (V : Type) (_ : SetStructure V) (_ : Nonempty V) (_ : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙),
    JensenNFU.InjectionSets (fun x y : V => x ∈ y)

private theorem quotient_injection {T : Type} (A : TAlgK T) (h : A.AxK) :
    InjectionNF := by
  let V := A.NV h
  let _ : Nonempty V := ⟨A.nmk h A.z⟩
  let _ : SetStructure V := ⟨fun y x => A.nmem h x y⟩
  have hNF : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙 := models_nf_of_isNF (A.isNF h)
  exact ⟨V,inferInstance,inferInstance,hNF,A.injection h⟩

private theorem from_host {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗡𝗙𝗨𝗜]
    {W : Type} [SetStructure W] [Nonempty W]
    [s : Tarski.Structure ℒₛₑₜ W] [Tarski.Structure.Eq ℒₛₑₜ W] [Tarski.Structure.Mem ℒₛₑₜ W]
    (h : W↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗛) {i : W → M} {g : M} (Fx : HinU.FixModel g i) :
    InjectionNF := by
  rcases standardStructure_unique W s
  obtain ⟨hZF,hMH⟩ := zfh_models h
  let C := HinU.cutSysK (hH := hMH) Fx (fullZF_of_models hZF)
  exact quotient_injection C.talg C.talg_ax

theorem injection_nf_of_model (M : Type) [SetStructure M] [Nonempty M] [h : M↓[ℒₛₑₜ] ⊧* 𝗡𝗙𝗨𝗜𝗔] :
    InjectionNF := by
  obtain ⟨hUI,hA⟩ := nfuia_models h
  have := hUI
  have hi : Function.Injective (fun a : macTranslationA.Model M ↦ (a : M)) :=
    fun a b h => by cases a; cases b; cases h; rfl
  have hdom : ∀ x : M, Hin.Dom x ↔ ∃ w : macTranslationA.Model M, (w : M) = x := fun x =>
    ⟨fun hx => ⟨⟨x, (macDomainU_val_iff x).mpr hx⟩, rfl⟩,
      fun ⟨w, hw⟩ => hw ▸ (macDomainU_val_iff _).mp w.dom⟩
  have hD : (macTranslationA.Model M)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗛 := macModelA_models_zfh
  obtain ⟨g, Fx⟩ := HinU.fixModel_of_dom hA _ hi hdom macModelA_mem_iff
  exact from_host hD Fx

theorem injection_nf_of_consistent_nfcs (h : Entailment.Consistent 𝗡𝗙𝗔) : InjectionNF := by
  by_contra no
  apply (Entailment.consistent_iff_unprovable_bot.mp (consistent_nfuia_of_consistent_nfa h))
  apply SetTheory.complete.{0}
  intro M _ _ _
  exact (no (injection_nf_of_model M)).elim

#print axioms injection_nf_of_consistent_nfcs
end Fiber
