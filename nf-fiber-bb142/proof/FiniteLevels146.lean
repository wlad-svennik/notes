import UltraSet

/- Single finite levels of the Mahlo scheme. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace NFCS.FiniteMahlo

/-- The single extra axiom is the existence of an n-Mahlo cardinal. -/
def level (n : ℕ) : SetTheory := 𝗭𝗙𝗖 ∪ {Axiom.mahlo n}

theorem exact_scheme : 𝗭𝗙𝗖𝗠 = 𝗭𝗙𝗖 ∪ Set.range Axiom.mahlo := rfl

theorem models_scheme_iff {V : Type} [SetStructure V] [Nonempty V] :
    (V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖𝗠) ↔
      (V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖) ∧ ∀ n : ℕ, ∃ κ : V, MH.MahloW (fun _ : V ↦ True) n κ := by
  constructor
  · intro h
    exact ⟨models_theory_iff.mpr fun σ hσ => models_theory_iff.mp h σ (Or.inl hσ),
      fun n => (models_mahlo_iff n).mp (models_theory_iff.mp h _ (Or.inr ⟨n, rfl⟩))⟩
  · rintro ⟨hZ, hM⟩
    exact models_zfcm hZ hM

theorem level_zero_iff {V : Type} [SetStructure V] [Nonempty V] :
    (V↓[ℒₛₑₜ] ⊧ Axiom.mahlo 0) ↔ ∃ κ : V, MH.InaccW (fun _ : V ↦ True) κ :=
  models_mahlo_iff 0

theorem level_in_scheme (n : ℕ) : level n ⪯ 𝗭𝗙𝗖𝗠 := by
  apply Entailment.WeakerThan.ofSubset
  intro φ h
  rcases h with hZ | hM
  · exact Or.inl hZ
  · exact Or.inr ⟨n, (show φ = Axiom.mahlo n from hM).symm⟩

/-- Each larger finite level proves the lower ones by downward closure. -/
theorem level_mono {i j : ℕ} (hij : i ≤ j) : level i ⪯ level j := by
  let _ : 𝗘𝗤 _ ⪯ level j :=
    Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 _ ⪯ 𝗭𝗙𝗖)
      (Entailment.WeakerThan.ofSubset fun _ h => Or.inl h)
  refine Entailment.WeakerThan.ofAxm! fun {φ} hφ => ?_
  rcases hφ with hZ | hM
  · exact Entailment.by_axm (Or.inl hZ)
  · rw [show φ = Axiom.mahlo i from hM]
    apply SetTheory.complete.{0}
    intro V _ _ hV
    obtain ⟨κ, hκ⟩ := (models_mahlo_iff j).mp
      (models_theory_iff.mp hV _ (Or.inr rfl))
    exact (models_mahlo_iff i).mpr ⟨κ, MH.mahloW_mono _ hij hκ⟩

/-- A finite set of axioms used by a proof has a common upper level. -/
theorem finite_bound (S : SetTheory) (fin : S.Finite) (sub : S ⊆ 𝗭𝗙𝗖𝗠) :
    ∃ n : ℕ, S ⪯ level n := by
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨0, Entailment.WeakerThan.ofSubset (Set.empty_subset _)⟩
  | @insert ψ S _ _ ih =>
    obtain ⟨n, hn⟩ := ih fun φ hφ => sub (Set.mem_insert_of_mem _ hφ)
    have single : ∃ k, level k ⊢ ψ := by
      rcases sub (Set.mem_insert ψ S) with h | ⟨k, rfl⟩
      · exact ⟨0, Entailment.by_axm (Or.inl h)⟩
      · exact ⟨k, Entailment.by_axm (Or.inr rfl)⟩
    obtain ⟨k, hk⟩ := single
    refine ⟨max n k, Entailment.WeakerThan.ofAxm! fun {φ} hφ => ?_⟩
    rcases hφ with rfl | hm
    · exact (level_mono (le_max_right n k)).pbl hk
    · exact (level_mono (le_max_left n k)).pbl (hn.pbl (Entailment.by_axm hm))

/-- Finite use of axioms reduces every scheme proof to a single level. -/
theorem provable_iff (φ : Sentence ℒₛₑₜ) :
    (𝗭𝗙𝗖𝗠 ⊢ φ) ↔ ∃ n : ℕ, level n ⊢ φ := by
  constructor
  · intro h
    obtain ⟨S, hs, fin, proof⟩ := Entailment.Compact.finite_provable h
    obtain ⟨n, hn⟩ := finite_bound S ((Set.adjunctiveSet_finite_iff S).mp fin) hs
    exact ⟨n, hn.pbl proof⟩
  · rintro ⟨n, proof⟩
    exact (level_in_scheme n).pbl proof

theorem consistent_iff :
    Entailment.Consistent 𝗭𝗙𝗖𝗠 ↔ ∀ n : ℕ, Entailment.Consistent (level n) := by
  constructor
  · intro h n
    exact Entailment.Consistent.of_le h (level_in_scheme n)
  · intro h
    apply Entailment.consistent_iff_unprovable_bot.mpr
    intro proof
    obtain ⟨n, hp⟩ := (provable_iff ⊥).mp proof
    exact (Entailment.consistent_iff_unprovable_bot.mp (h n)) hp

#check models_scheme_iff
#check level_zero_iff
#check level_mono
#check provable_iff
#check consistent_iff
#print axioms exact_scheme
#print axioms models_scheme_iff
#print axioms level_zero_iff
#print axioms level_mono
#print axioms finite_bound
#print axioms provable_iff
#print axioms consistent_iff
end NFCS.FiniteMahlo
