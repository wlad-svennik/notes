import Assignment

/- The PA payload is on the left. In particular the raw pair with
   payload zero is a reserved table, including in the inverse row. -/
namespace FusionModel
open Points Classical
universe u
structure SuffixLaws {X : Type u} (U : Frame X) where
  diff : U.o ≠ U.K 0
  attach : ∀ x y, U.attach x y = U.pair y x
  gate : ∀ x y t, U.T (U.pair t x) y = if x=y then t else U.o
  key : X → X
  normal : ∀ x y, key (U.pair x y) = y
  special : ∀ i, key (U.K i) = U.v i
  inverse : ∀ {f}, U.allowed f → ∀ x y, key y = f x → f (U.inv f y) = f x
  skip : ∀ i, U.T (U.K i) (U.v i) = U.o
  blank : ∀ x, U.T (U.K 0) x = U.o
  store : ∀ i, 0<i → ∀ y, U.T (U.K i) (U.T (U.v i) y) = U.F i (U.T (U.v i) y)

namespace SuffixLaws
variable {X : Type u} {U : Frame X} (L : SuffixLaws U)
include L
theorem gateAt (i j) {k} (hk : 0<k) :
    U.v (D i j k) = if U.v i = U.v j then U.v k else U.o := by
  rw [D,U.read (prpos k i),U.pairing hk,L.gate]

theorem diagRow (a b c) : Satisfies U.v (diag a b c) := by
  apply Satisfies.arrow
  intro e
  by_cases h : a=0
  · subst a
    rw [D,U.read (prpos 0 b),show pr 0 b = Q b from rfl,U.atQ,← e,L.skip,U.v0]
  · rw [L.gateAt b c (Nat.pos_of_ne_zero h),ite_eq_left e]

theorem offRow (a b c) (hc : 0<c) : Satisfies U.v (off a b c) := by
  apply Satisfies.atomEq
  have left : U.v (D b c (ap a b)) =
      if U.v b = U.v c then U.v (ap a b) else U.o := by
    by_cases h : 0<ap a b
    · exact L.gateAt b c h
    have i := CountUp.le_left b a
    have j := CountUp.le_right b a
    unfold ap at h
    obtain ⟨rfl,rfl⟩ : a=0 ∧ b=0 := by omega
    change U.v (D 0 c 0) = if U.v 0=U.v c then U.v 0 else U.o
    rw [D,U.read (prpos 0 0),show pr 0 0 = Q 0 from rfl,U.atQ,L.blank,U.v0]
    split <;> rfl
  rw [left,L.gateAt b c (argPos a hc),U.application,U.application]
  split
  · rename_i e
    rw [e]
  · rfl

theorem keyAt (i j) : L.key (U.v (pr i j)) = U.v j := by
  by_cases h : i=0
  · subst i
    rw [show pr 0 j=Q j from rfl,U.atQ,L.special]
  · rw [U.pairing (Nat.pos_of_ne_zero h),L.normal]

theorem invRow (a b c) (hc : 0<c) : Satisfies U.v (inv a b c) := by
  apply Satisfies.atomEq
  rw [U.application,U.application,U.composition c (j:=H c) (apPos hc 0),U.witness hc]
  exact (L.inverse (U.good c) (U.v b) _ ((L.keyAt _ _).trans (U.application c b))).symm

theorem suffixRow (a b c) (ha : 0<a) : Satisfies U.v (suff a b c) := by
  apply Satisfies.arrow
  intro e
  rw [U.application,U.attached,L.attach,U.pairing ha,e]

theorem storageRow (a b c) (hc : 0<c) : Satisfies U.v (storage a b c) := by
  apply Satisfies.atomEq
  rw [U.application,U.read (i:=Q c) (prpos _ _),U.read hc,U.atQ,L.store c hc]

theorem rows : Rows U.v := by
  apply Satisfies.rows
  intro a b c hc n h
  have r1 := Satisfies.common U.v a b c
  have r2 := L.storageRow a b c hc
  have r3 := L.offRow a b c hc
  have r4 := U.forkRow a b c hc
  have r5 := L.diagRow a b c
  have r6 := U.compRow a b c hc
  have r7 := L.invRow a b c hc
  rw [asWritten] at h
  split at h <;> simp only [body,List.mem_cons,List.not_mem_nil,or_false] at h
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> with_reducible assumption
  · rename_i ne
    have r8 := L.suffixRow a b c (Nat.pos_of_ne_zero ne)
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> with_reducible assumption
end SuffixLaws
end FusionModel
#print axioms FusionModel.SuffixLaws.rows
