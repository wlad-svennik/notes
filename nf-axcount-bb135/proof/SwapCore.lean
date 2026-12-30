import SwapDefs

/-!
The directed edges start at a reserved label and continue along tester rows
indexed by the internal naturals. Their sources are unique because zero
is omitted by successor. Pairing K of the source with the target thus
gives disjoint transpositions, all away from the identity.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace CompactCount.Swap
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V]

structure Start (a : Cascade.Algebra V) where
  val : V
  safe : ∀ x, a.row x ≠ val

def Jump (a : Cascade.Algebra V) (N : Field V) (q : Start a) (x y : V) : Prop :=
  (x = q.val ∧ y = a.row N.zero) ∨
    ∃ n, n ∈ N.D ∧ x = a.row n ∧ y = a.row (N.succ n)

def Adj (a : Cascade.Algebra V) (N : Field V) (q : Start a) (x y : V) : Prop :=
  (∃ t, x = a.k t ∧ Jump a N q t y) ∨ (∃ t, y = a.k t ∧ Jump a N q t x)

variable (a : Cascade.Algebra V) (N : Field V) (q : Start a)

theorem row_inj {x y : V} (eq : a.row x = a.row y) : x = y := by
  apply (a.special x).2
  rw [eq]
  exact (a.special y).1

theorem row_ne_eye (x : V) : a.row x ≠ a.e := by
  intro eq
  have xe : x = a.e := by
    have h := (a.special x).1
    rw [eq,a.identity] at h
    exact h
  subst x
  have all (u : V) : u = a.n := by
    have h := a.off a.e (a.k u) (a.diff u).symm a.e
    change a.f (a.f (a.row a.e) (a.k u)) a.e = a.n at h
    rw [eq,a.identity,a.ka] at h
    exact h
  obtain ⟨u,v,ne⟩ := a.nontrivial
  exact ne ((all u).trans (all v).symm)

theorem row_ne_k (x t : V) : a.row x ≠ a.k t := by
  intro eq
  have h := (a.special x).1
  rw [eq,a.ka] at h
  have all (u : V) : x = u := by
    apply (a.special x).2
    rw [eq,a.ka,h]
  obtain ⟨u,v,ne⟩ := a.nontrivial
  exact ne ((all u).symm.trans (all v))

theorem k_inj {x y : V} (eq : a.k x = a.k y) : x = y :=
  (a.ka x x).symm.trans ((congrArg (fun f => a.f f x) eq).trans (a.ka y x))

theorem jump_det (x y z : V) : Jump a N q x y → Jump a N q x z → y = z := by
  rintro (⟨h,rfl⟩ | ⟨n,_,h,rfl⟩) (⟨f,rfl⟩ | ⟨m,_,f,rfl⟩)
  · rfl
  · exact (q.safe m (f.symm.trans h)).elim
  · exact (q.safe n (h.symm.trans f)).elim
  · rw [row_inj a (h.symm.trans f)]

theorem jump_inj (x y z : V) : Jump a N q x z → Jump a N q y z → x = y := by
  rintro (⟨rfl,h⟩ | ⟨n,hn,rfl,h⟩) (⟨rfl,f⟩ | ⟨m,hm,rfl,f⟩)
  · rfl
  · exact (N.omitZero m (row_inj a (h.symm.trans f))).elim
  · exact (N.omitZero n (row_inj a (f.symm.trans h))).elim
  · rw [N.inj _ _ hn hm (row_inj a (h.symm.trans f))]

theorem jump_target {x y : V} (h : Jump a N q x y) : ∃ n, y = a.row n := by
  rcases h with ⟨_,e⟩ | ⟨_,_,_,e⟩ <;> exact ⟨_,e⟩

theorem adj_det (x y z : V) : Adj a N q x y → Adj a N q x z → y = z := by
  rintro (⟨s,h,j⟩ | ⟨s,h,j⟩) (⟨t,f,g⟩ | ⟨t,f,g⟩)
  · obtain rfl := k_inj a (h.symm.trans f)
    exact jump_det a N q _ _ _ j g
  · obtain ⟨n,e⟩ := jump_target a N q g
    exact (row_ne_k a n s (e.symm.trans h)).elim
  · obtain ⟨n,e⟩ := jump_target a N q j
    exact (row_ne_k a n t (e.symm.trans f)).elim
  · rw [h,f,jump_inj a N q s t x j g]

theorem adj_off (y : V) : ¬Adj a N q a.e y := by
  rintro (⟨s,h,_⟩ | ⟨_,_,j⟩)
  · exact a.diff s h.symm
  · obtain ⟨n,e⟩ := jump_target a N q j
    exact row_ne_eye a n e.symm

end CompactCount.Swap
#print axioms CompactCount.Swap.jump_det
#print axioms CompactCount.Swap.adj_det
#print axioms CompactCount.Swap.adj_off
