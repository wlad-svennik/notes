import KRelabel
import SwapCore

/-! After the relabelling the counting map sends every tester row to the
identity. The reason is that no tester row is constant or the identity. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace KRelabel
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open CompactCount.Swap
variable {V : Type} [SetStructure V] (a : Cascade.Algebra V)
local infixl:70 " ⋆ " => a.f
variable (p : V) (ip : ∀ x, a.f p (a.f p x) = x)
variable (fix : a.f p a.e = a.e)
include ip fix in
theorem countRows (j : V) (sj : a.Select j) (f : V)
    (advance : ∀ x, f ⋆ (f ⋆ x)=p ⋆ a.k (f ⋆ x))
    (zero : ∀ x, p ⋆ x ≠ a.e → (∀ u, p ⋆ x ≠ a.k u) → f ⋆ x = a.e) :
    let b := algebra a p ip fix
    let J := changeChoose a p j
    let F := p ⋆ f
    b.Select J ∧
      (∀ x y, b.f (b.f F (b.f F x)) y = b.f F x) ∧
      (∀ y, b.f (b.f F J) y = y) ∧
      (∀ c, b.f F (b.row c) = b.e) := by
  intro b J F
  have sel : b.Select J := select a p ip fix j sj
  have act (x : V) : b.f F x = f ⋆ x := by
    change p ⋆ (p ⋆ f) ⋆ x = _
    rw [ip]
  have ne : p ⋆ J ≠ a.e := by
    intro h
    apply Cascade.Algebra.never sel b.e
    change p ⋆ J ⋆ a.e = a.e
    rw [h,a.identity]
  have nc (u : V) : p ⋆ J ≠ a.k u := by
    intro h
    have all (x : V) : b.k x = u := by
      rw [← Cascade.Algebra.extract sel]
      change p ⋆ J ⋆ (b.row x) = u
      rw [h,a.ka]
    obtain ⟨x,y,xy⟩ := b.nontrivial
    apply xy
    calc
      x = b.f (b.k x) x := (b.ka _ _).symm
      _ = b.f (b.k y) x := by rw [all,all]
      _ = y := b.ka _ _
  refine ⟨sel,?_,?_,?_⟩
  · intro x y
    rw [act,act,advance]
    exact b.ka _ _
  · intro y
    rw [act,zero J ne nc]
    exact b.identity _
  · intro c
    rw [act]
    apply zero
    · intro h
      apply row_ne_eye b c
      change b.row c = a.e
      exact (ip _).symm.trans ((congrArg (a.f p) h).trans fix)
    · intro u h
      apply row_ne_k b c u
      exact (ip _).symm.trans (congrArg (a.f p) h)
#print axioms countRows
end KRelabel
