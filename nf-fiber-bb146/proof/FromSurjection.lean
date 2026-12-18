import Filter
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
open Classical FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFFn NFFn.NF188Finite Hin
namespace CompactCS
noncomputable section
variable {V : Type} [SetStructure V] [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]

theorem single (cs : SurjectionPrinciple V) (a : Cascade.Algebra V)
    (ha : a.f = oldApp) (hk : a.k = oldK) (j : V) (sel : a.Select j) (hn : a.n = j)
    (s : V) : ∃ w, Fiber.Single a.f a.row j s w := by
  let T := Fiber.test a.f a.row j s
  have row (x) : a.row x ≠ j := by
    intro e
    exact Cascade.Algebra.never sel x (e ▸ (a.special x).1)
  by_cases good : ∀ u, ∃ x, T (a.f s x) = a.f s u
  · have get : ∃ w, ∀ h, a.f w h = a.f s (a.f (a.f j h) j) := by
      unfold T Fiber.test Cascade.Algebra.row at good
      rw [ha,hk] at good
      rw [ha]
      exact liftRead cs a.q s j good
    obtain ⟨w,hw⟩ := get
    have mask : ∃ f, ∀ h, a.f f h =
        if h ≠ j ∧ T (a.f w h) = a.f s j then a.f w h else j := by
      unfold T Fiber.test Cascade.Algebra.row
      rw [ha,hk]
      exact filter j w s a.q (oldApp s j)
    obtain ⟨f,hf⟩ := mask
    have fj : a.f f j = j := by simp [hf]
    refine ⟨f,fun x => ?_⟩
    change a.f (a.f (a.row (a.f s (a.f f j))) (T (a.f s x))) (a.f s x) = _
    rw [fj,hf,hw,Cascade.Algebra.extract sel,a.ka]
    by_cases h : T (a.f s x) = a.f s j
    · rw [ite_eq_left ⟨row x,h⟩,h]
      exact a.diag _ _
    · rw [ite_eq_right (fun q => h q.2)]
      exact (a.off _ _ (Ne.symm h) _).trans hn
  · obtain ⟨u,miss⟩ := Classical.not_forall.mp good
    have get : ∃ w, a.f w j = u ∧ ∀ h, h ≠ j → a.f w h = j := by
      rw [ha]
      exact patchAt j u
    obtain ⟨w,wj,wh⟩ := get
    refine ⟨w,fun x => ?_⟩
    rw [wj,wh _ (row x)]
    exact (a.off _ _ (fun h => miss ⟨x,h.symm⟩) _).trans hn

theorem constructs (cs : SurjectionPrinciple V) : Nonempty (Fiber.System V) := by
  obtain ⟨a,j,ha,hk,hn,sel⟩ := markedAlgebra (V:=V)
  refine ⟨⟨a.f,a.row,j,a.gen,Cascade.Algebra.fixed sel,Cascade.Algebra.distinct sel,
    ?_,a.action,a.diag,?_,single cs a ha hk j sel hn⟩⟩
  · intro x y
    rw [Cascade.Algebra.extract sel,a.ka]
  · obtain ⟨w,hw⟩ := a.choice_w
    intro b c
    refine ⟨w b c,fun u => ?_⟩
    by_cases eq : b=c
    · subst c
      exact (a.diag _ _).trans (a.diag _ _).symm
    · have neq := mt (hw b c) eq
      exact (a.off _ _ (Ne.symm neq) _).trans (a.off _ _ (Ne.symm eq) _).symm
end
end CompactCS
#print axioms CompactCS.constructs
