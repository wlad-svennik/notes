import IndexSpace
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open JensenNFU.TFm (scons scons_zero scons_succ)
namespace FFL.FirstOrder.FNF.FiberShift
noncomputable section
variable {M : Type} [Tarski.Structure ℒλ M] [Tarski.Structure.Eq ℒλ M] [Nonempty M]
  [hM : M↓[ℒλ] ⊧* 𝗙𝗡𝗙]
local infixl:70 " ⬝ " => App

def Tail (f z a : M) : Prop := ∀ n m x, Ap f n m → (Ap z m x ↔ Ap a n x)
def tailB : BT [3,3,3] (fun v : Nat → M => Tail (v 0) (v 1) (v 2)) :=
  BT.all 0 (BT.all 0 (BT.all 0 ((apB.sub [3,2,1] 0).imp
    ((apB.sub [4,1,0] 0).iff (apB.sub [5,2,0] 0)))))

/-- Put x into the spare row and shift the whole sequence up one row. -/
def Cons (f e x a p : M) := p = kp e x ∨ ∃ n m y, Ap f n m ∧ Ap a n y ∧ p = kp m y

def consB : BT [3,0,0,3,2] (fun v : Nat → M => Cons (v 0) (v 1) (v 2) (v 3) (v 4)) :=
  (kpB.sub [4,1,2] 0).or (BT.ex 0 (BT.ex 0 (BT.ex 0
    ((apB.sub [3,2,1] 0).and ((apB.sub [6,2,0] 0).and (kpB.sub [7,1,0] 0))))))

def Push (f e x a z : M) := IsSet z ∧ ∀ p, Mem p z ↔ Cons f e x a p
def pushB : BT [3,0,0,3,3] (fun v : Nat → M => Push (v 0) (v 1) (v 2) (v 3) (v 4)) :=
  (BT.isSet 4 2 rfl).and (BT.all 2 ((BT.mem 0 5 2 rfl rfl).iff (consB.sub [1,2,3,4,0] 0)))

theorem push (f e x a : M) : ∃ z, Push f e x a z :=
  (consB.sub (Γ':=[2,3,0,0,3]) [1,2,3,4,0] 0).set
    (scons f (scons e (scons x (fun _ => a))))

theorem push_unique {f e x a z w : M} (p : Push f e x a z) (q : Push f e x a w) : z=w :=
  (eq_set_iff q.1).mpr ⟨p.1,fun t => (p.2 t).trans (q.2 t).symm⟩

namespace Grid
variable {X : M} (A : Grid X)

theorem unpack {a n x : M} (ha : Mem a A.Y) (h : Ap a n x) : Mem n A.N ∧ Mem x X := by
  obtain ⟨t,y,ht,hy,e⟩ := (A.pair _).mp ((mem_pow.mp ha).2 _ h)
  obtain ⟨rfl,rfl⟩ := kp_inj e
  exact ⟨ht,hy⟩

theorem tail_unique {a b z : M} (ha : Mem a A.Y) (hb : Mem b A.Y)
    (p : Tail A.f z a) (q : Tail A.f z b) : a=b := by
  have sub {v w : M} (hv : Mem v A.Y) (t : Tail A.f z v) (u : Tail A.f z w) :
      Sub v w := by
    intro r hr
    obtain ⟨n,x,hn,_,rfl⟩ := (A.pair _).mp ((mem_pow.mp hv).2 _ hr)
    obtain ⟨m,h⟩ := A.step.tot n hn
    exact (u n m x h).mp ((t n m x h).mpr hr)
  exact (eq_set_iff (mem_pow.mp hb).1).mpr
    ⟨(mem_pow.mp ha).1,fun _ => ⟨sub ha p q _,sub hb q p _⟩⟩

theorem pushed {x a z : M} (hx : Mem x X) (ha : Mem a A.Y) (e : Push A.f A.e x a z) :
    Mem z A.Y ∧ Tail A.f z a := by
  constructor
  · refine mem_pow.mpr ⟨e.1,?_⟩
    intro p hp
    apply (A.pair p).mpr
    rcases (e.2 p).mp hp with rfl|⟨n,m,y,h,g,rfl⟩
    · exact ⟨_,_,A.zero,hx,rfl⟩
    · exact ⟨_,_,(A.step.dom _ _ h).2,(A.unpack ha g).2,rfl⟩
  · intro n m y h
    apply (e.2 _).trans
    constructor
    · rintro (eq|⟨n',m',y',g,j,eq⟩)
      · obtain ⟨rfl,_⟩ := kp_inj eq
        exact False.elim (A.miss n h)
      · obtain ⟨rfl,rfl⟩ := kp_inj eq
        rw [A.step.inj _ _ _ h g]
        exact j
    · exact fun g => Or.inr ⟨_,_,_,h,g,rfl⟩

theorem first {x y a z : M} (p : Push A.f A.e x a z) (q : Push A.f A.e y a z) : x=y := by
  rcases (q.2 _).mp ((p.2 _).mpr (Or.inl rfl)) with h|⟨n,m,w,g,_,h⟩
  · exact (kp_inj h).2
  · obtain ⟨rfl,_⟩ := kp_inj h
    exact False.elim (A.miss n g)

theorem empty : Mem emp A.Y := mem_pow.mpr ⟨isSet_emp,fun z h => (not_mem_emp z h).elim⟩

/-- No constant can be a Kuratowski pair. -/
theorem pair_nonconstant {k : M} (hk : ∀ t, k ⬝ t = k ⬝ emp) (n x : M) : k ≠ kp n x := by
  rintro rfl
  have hy : Mem (sing n) (kp n x) := mem_upr.mpr (Or.inl rfl)
  have hz : Mem emp (kp n x) := ⟨hy.1,(hk _).symm.trans hy.2⟩
  rcases mem_upr.mp hz with h|h
  · exact not_mem_emp n (by rw [h];exact mem_sing.mpr rfl)
  · exact not_mem_emp n (by rw [h];exact mem_upr.mpr (Or.inl rfl))

theorem excludes {k z : M} (hk : ∀ t, k ⬝ t = k ⬝ emp) (hz : z ⬝ k = TT) :
    ¬Mem z A.Y := by
  intro h
  obtain ⟨hs,sub⟩ := mem_pow.mp h
  obtain ⟨n,x,_,_,e⟩ := (A.pair _).mp (sub k ⟨hs,hz⟩)
  exact pair_nonconstant hk n x e

end Grid
end
end FFL.FirstOrder.FNF.FiberShift
