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
    (s : V) : ∃ u w, Fiber.Single a.f a.row j s u w := by
  let T := Fiber.test a.f a.row j s
  by_cases good : ∀ u, ∃ x, T (a.f s x) = a.f s u
  · have get : ∃ w, ∀ h, a.f w h = a.f s (a.f (a.f j h) j) := by
      unfold T Fiber.test Cascade.Algebra.row at good
      rw [ha,hk] at good
      rw [ha]
      exact liftRead cs a.q s j good
    obtain ⟨w,hw⟩ := get
    let g := a.f (a.f a.gen w) (a.k s)
    have hg (x) : a.f g x = a.f (a.f s x) s := by
      unfold g
      rw [a.action,a.ka,hw,Cascade.Algebra.extract sel,a.ka]
    have mask : ∃ f, ∀ h, a.f f h =
        if T (a.f s h) = a.f s j then a.f g h else j := by
      unfold T Fiber.test Cascade.Algebra.row
      rw [ha,hk]
      exact filter j g s a.q (oldApp s j)
    obtain ⟨f,hf⟩ := mask
    refine ⟨j,f,fun x => ?_⟩
    change a.f (a.f (a.row (a.f s j)) (T (a.f s x))) (a.f (a.f s x) s) = _
    rw [hf,hg]
    by_cases h : T (a.f s x) = a.f s j
    · rw [ite_eq_left h,h]
      exact a.diag _ _
    · rw [ite_eq_right h]
      exact (a.off _ _ (Ne.symm h) _).trans hn
  · obtain ⟨u,miss⟩ := Classical.not_forall.mp good
    refine ⟨u,a.k j,fun x => ?_⟩
    rw [a.ka]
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
