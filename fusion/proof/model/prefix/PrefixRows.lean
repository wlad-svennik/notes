import Assignment

/- The prefix programs share seven rows. Their guards differ, but the
   realizations below validate both common-target and prefix rows even
   when a=0. In particular Q(0) really does act by prefixing. -/
namespace FusionModel
open Points Classical
universe u

structure PrefixLaws {X : Type u} (U : Frame X) : Prop where
  diff : U.o ≠ U.K 0
  attach : ∀ x y, U.attach x y = U.pair x y
  gate : ∀ x y t, U.T (U.pair x t) y = if x=y then t else U.o
  inv : ∀ {f}, U.allowed f → ∀ x y, f (U.inv f (U.pair (f x) y)) = f x

namespace PrefixLaws
variable {X : Type u} {U : Frame X} (L : PrefixLaws U)
include L

theorem gateAt {i} (hi : 0<i) (j k) :
    U.v (D i j k) = if U.v i = U.v j then U.v k else U.o := by
  rw [D,U.read (prpos i k),U.pairing hi,L.gate]

theorem diagRow (a b c) (hc : 0<c) : Satisfies U.v (diag a b c) := by
  apply Satisfies.arrow
  intro e
  rw [L.gateAt hc,ite_eq_left e.symm]

theorem offRow (a b c) (hc : 0<c) : Satisfies U.v (off a b c) := by
  apply Satisfies.atomEq
  rw [L.gateAt hc,L.gateAt hc,U.application,U.application]
  split
  · rename_i e
    rw [e]
  · rfl

theorem invRow (a b c) (hc : 0<c) : Satisfies U.v (Points.inv a b c) := by
  apply Satisfies.atomEq
  rw [U.application,U.application,U.pairing (apPos hc b),U.application,
    U.composition c (j:=H c) (apPos hc 0),U.witness hc,L.inv (U.good c)]

theorem prefRow (a b c) (hc : 0<c) : Satisfies U.v (pref a b c) := by
  apply Satisfies.arrow
  intro e
  rw [U.application,U.attached,L.attach,U.pairing hc,e]

theorem rows (store : ∀ a b c, 0<c → Satisfies U.v (storage a b c)) : Rows U.v := by
  apply Satisfies.rows
  intro a b c hc n h
  have r1 := store a b c hc
  have r2 := L.offRow a b c hc
  have r3 := U.forkRow a b c hc
  have r4 := U.compRow a b c hc
  have r5 := L.invRow a b c hc
  have r6 := L.diagRow a b c hc
  have r7 := L.prefRow a b c hc
  have r8 := Satisfies.common U.v a b c
  rw [asWritten] at h
  split at h <;> simp only [body,List.mem_cons,List.not_mem_nil,or_false] at h
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> with_reducible assumption
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> with_reducible assumption
end PrefixLaws
end FusionModel
#print axioms FusionModel.PrefixLaws.rows
