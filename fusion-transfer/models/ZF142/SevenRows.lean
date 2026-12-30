import Assignment
/- Truth of the seven rows in a frame whose gate reads one-entry tables. -/
namespace FusionModel
open Points Classical
universe u

structure GateLaws {X : Type u} (U : Frame X) : Prop where
  diff : U.o ≠ U.K 0
  attach : ∀ x y, U.attach x y = U.pair x y
  gate : ∀ x y t, U.T (U.pair t x) y = if x=y then t else U.o
  inv : ∀ {f}, U.allowed f → ∀ x, f (U.inv f (f x)) = f x

namespace GateLaws
variable {X : Type u} {U : Frame X} (L : GateLaws U)
include L

theorem gateAt {i} (hi : 0<i) (j k) :
    U.v (D i j k) = if U.v i = U.v j then U.v k else U.o := by
  rw [D,U.read (prpos k i),U.pairing k hi,L.gate]

theorem diagRow (a b c) (hc : 0<c) : Satisfies U.v (diag a b c) := by
  apply Satisfies.arrow
  intro e
  rw [L.gateAt hc,ite_eq_left e.symm]

theorem collapsed (a) (x) : U.F (R a) x = U.F a x := by
  by_cases h : a = 0
  · subst h; rfl
  have ha : 0<a := Nat.pos_of_ne_zero h
  rw [R,U.composition _ ha,U.composition a (j:=H a) (apPos ha 0),U.witness ha,L.inv (U.good a)]

theorem offRow (a b c) (hc : 0<c) : Satisfies U.v (off a b c) := by
  apply Satisfies.atomEq
  rw [L.gateAt hc,L.gateAt hc,U.application,U.application,L.collapsed]
  split
  · rename_i e
    rw [e]
  · rfl

theorem prefRow (a b c) (ha : 0<a) : Satisfies U.v (pref a b c) := by
  apply Satisfies.arrow
  intro e
  rw [U.application,U.attached,L.attach,U.pairing b ha,e]

theorem rows (store : ∀ a b c, 0<c → Satisfies U.v (storage a b c)) : Rows U.v := by
  apply Satisfies.rows
  intro a b c hc n h
  have r1 := store a b c hc
  have r2 := L.offRow a b c hc
  have r3 := U.forkRow a b c hc
  have r4 := U.compRow a b c hc
  have r6 := L.diagRow a b c hc
  have r8 := Satisfies.common U.v a b c
  rw [asWritten] at h
  split at h
  all_goals simp only [body,List.mem_cons,List.not_mem_nil,or_false] at h
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> with_reducible assumption
  · rename_i ha
    have r7 := L.prefRow a b c (Nat.pos_of_ne_zero ha)
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> with_reducible assumption
end GateLaws
end FusionModel
#print axioms FusionModel.GateLaws.rows
