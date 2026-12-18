import Gate42
import GateChain145

/- Code 2 as a term is J F, the generator. As a formula it is J = F. -/
namespace KCode
open Gate42 CountUp
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
section Upper
variable {V : Type} (m : Cascade.Base V)
def chosen : Prop :=
  let f := m.a
  (∀ x y, m.ap (m.ap f (m.ap f x)) y = m.ap f x) ∧
  (∀ x, m.ap (m.ap f x) x = x)
theorem exclude (pick : chosen m) : ¬Generated 2 := by
  intro h
  apply Loose.reject m
  apply (Tiny.atom _ 0 1).mp
  refine Gate42.valid (Loose.real m) ?_ ?_ h
  · intro c x
    unfold Loose.truth Loose.val
    simp only [twice,once,shift,Fresh.mi,Fresh.mz,Fresh.mo]
    simp only [← Cascade.a_eq]
    simp only [Cascade.vap,Cascade.vzero,Cascade.vone]
    exact pick.1 (Loose.val m c) (Loose.val m x)
  · intro t a c
    unfold Loose.truth Loose.val
    simp only [once,shift,Fresh.mi,Fresh.mo]
    simp only [← Cascade.a_eq]
    simp only [Cascade.vap,Cascade.vone]
    rw [pick.2]
theorem upper (a : Cascade.Algebra V) (J F : V)
    (fix : a.f J J = J) (distinct : J ≠ F)
    (extract : ∀ x, a.f J (a.row x) = a.k x)
    (nameG : a.f J F = a.gen)
    (can : ∀ x y, a.f (a.f F (a.f F x)) y = a.f F x)
    (hit : ∀ x, a.f (a.f F x) x = x) : ¬Gate42.Generated 2 := by
  obtain ⟨sep,hs⟩ := a.choice_w
  let M : Cascade.Base V := ⟨a.f,J,F,a.n,a.k,a.row,sep,
    fix,distinct,a.ka,extract,by rw [nameG]; exact a.action,a.diag,a.off,hs⟩
  refine exclude M ?_
  simp only [chosen,M]
  exact ⟨can,hit⟩
end Upper
#print axioms upper
end KCode
