import FiberLogic
import CascadeSelector

namespace CompactCS
open Classical
variable {V : Type} (a : Cascade.Algebra V) (j : V)
local infixl:70 " ⋆ " => a.f

/-- The selector cannot itself be a tester. -/
theorem tag_ne (sel : a.Select j) (z : V) : a.row z ≠ j := by
  intro he
  exact Cascade.Algebra.never sel z ((congrArg (fun t => a.f t z) he.symm).trans
    (a.special z).1)

/-- The two constructions of the graph use different values at j.
Both require only one reader per selector in the packed calculus. -/
theorem packReader (sel : a.Select j) (hn : a.n = j)
    (patch : ∀ u, ∃ w, w ⋆ j = u ∧ ∀ h, h ≠ j → w ⋆ h = j)
    (s : V)
    (lift : (∀ u, ∃ x, s ⋆ a.row (s ⋆ x) = s ⋆ u) →
      ∃ w, w ⋆ j = j ∧ ∀ h, h ≠ j → (∃ t, s ⋆ t = j ⋆ h ⋆ j) →
        w ⋆ h = if s ⋆ h = s ⋆ j then j ⋆ h ⋆ j else j) :
    ∃ w, Fiber.NewRead a.f a.row j s (w ⋆ j) w := by
  by_cases good : ∀ u, ∃ x, s ⋆ a.row (s ⋆ x) = s ⋆ u
  · obtain ⟨w,hj,hw⟩ := lift good
    refine ⟨w,fun x => ?_⟩
    have e : j ⋆ a.row (s ⋆ x) ⋆ j = s ⋆ x := by
      rw [Cascade.Algebra.extract sel,a.ka]
    rw [hj,hw _ (tag_ne a j sel _) ⟨x,e.symm⟩,e]
    by_cases hit : s ⋆ a.row (s ⋆ x) = s ⋆ j
    · rw [ite_eq_left hit,hit]
      exact a.diag _ _
    · rw [ite_eq_right hit]
      exact (a.off _ _ (Ne.symm hit) _).trans hn
  · obtain ⟨u,miss⟩ := Classical.not_forall.mp good
    obtain ⟨w,hj,hw⟩ := patch u
    refine ⟨w,fun x => ?_⟩
    rw [hj,hw _ (tag_ne a j sel _)]
    exact (a.off _ _ (fun eq => miss ⟨x,eq.symm⟩) _).trans hn
end CompactCS
#print axioms CompactCS.packReader
