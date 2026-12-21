import Stages150
namespace Fusion.Universe
open Gate42 RawImage P
noncomputable section
set_option maxHeartbeats 2000000

theorem distinct : pt 0 ≠ pt 1 := by
  have q : pt 0 = o := by unfold pt; rw [origin]
  rw [q,show (1:Nat)=Q 0 from rfl,atQ]
  unfold K Stage.tag table
  exact P.noConfusion

theorem prodAction (f x) : pt (an f x) = act f (pt x) := by
  by_cases p : 0 < an f x
  · unfold pt;rw [even p]; rfl
  have ⟨e,u⟩ : f=0 ∧ x=0 := by
    have a := CountUp.le_left x f
    have b := CountUp.le_right x f
    unfold an at p
    omega
  subst x;subst f
  change pt 0 = act 0 (pt 0)
  rw [act_zero]
  unfold pt
  rw [origin]
  rfl

def concrete : Model P where
  pt := pt
  act := act
  pair := pair
  sep := distinct
  app := prodAction
  pairing := by
    intro x p y
    unfold pt
    rw [odd,ite_eq_right (Nat.ne_of_gt p)]
    rfl
  pre := by
    intro i p x
    unfold Q act
    rw [odd,ite_eq_left rfl]
    change (if i=0 then firstAct else fun t => pair (pt i) t) x = _
    rw [ite_eq_right (Nat.ne_of_gt p)]
  left := by
    intro x y
    rw [act_one]
    rfl
  comp := by
    intro f g p x
    unfold act
    rw [even (posJ f p)]
    change (if g=0 then sectionOf (act f) else fun t => act f (act g t)) x = _
    rw [ite_eq_right (Nat.ne_of_gt p)]
    rfl
  fork := by
    intro f p g x
    unfold act
    rw [odd,ite_eq_right (Nat.ne_of_gt p)]
    rfl
  inv := by
    intro f p x
    unfold act H
    rw [even (posI 0 p)]
    exact section_law _ _
  diag := by
    intro x y
    rw [act_zero]
    change read (pair x y) x = y
    rw [read_pair,ite_eq_left rfl]
  coeq := by
    intro x y f
    rw [act_zero]
    change read (pair x (act f x)) y = read (pair x (act f y)) y
    rw [read_pair,read_pair]
    split
    next e => rw [e]
    · rfl
  fused := by
    intro c p a x
    dsimp only
    rw [act_zero,atQ,atQ,atQ]
    exact realization p a x

theorem consistent : ¬ Generated 2 := concrete.consistent

open NFCS.Binary
/-- This proof uses Lean's universe hierarchy. It does not assert that ZF
    proves the existence of a universe closed under all small families. -/
theorem runs_forever : ¬ Halts compact ⟨0,0,0⟩ := mt blank_iff.mp consistent

#print axioms concrete
#print axioms consistent
#print axioms runs_forever
end
end Fusion.Universe
