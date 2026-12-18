import SwapCore

/-! The two graph presentations in the old application chart.
The two copies of the number index in Lift are one type apart.
Counting equates them on the full internal field. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Classical FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFFn NFFn.NF188Finite

namespace CompactCount.Swap
noncomputable section
variable {V : Type} [SetStructure V] [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]
variable (a : Cascade.Algebra V) (ha : a.f = oldApp) (hk : a.k = oldK)
local infixl:70 " ⋆ " => a.f

include ha in
private theorem represented {R : V → V → Prop} (d : V → V)
    (graph : ∃ G : V, ∀ b, b ∈ G ↔ ∃ x y, Pr b x y ∧ Extend R (d x) x y)
    (det : ∀ x y z, R x y → R x z → y=z) :
    ∃ f, ∀ x y, f ⋆ x = y ↔ Extend R (d x) x y := by
  obtain ⟨G,hG⟩ := graph
  have total (x : V) : ∃ y, Extend R (d x) x y := by
    by_cases h : ∃ y, R x y
    · exact ⟨h.choose,Or.inl h.choose_spec⟩
    · exact ⟨d x,Or.inr ⟨h,rfl⟩⟩
  have unique (x y z : V) (h : Extend R (d x) x y) (k : Extend R (d x) x z) : y=z := by
    rcases h with h|⟨h,rfl⟩ <;> rcases k with k|⟨k,rfl⟩
    · exact det _ _ _ h k
    · exact (k ⟨_,h⟩).elim
    · exact (h ⟨_,k⟩).elim
    · rfl
  obtain ⟨f,hf⟩ := app_of_graph (G := fun x y => Extend R (d x) x y) hG total unique
  rw [ha]
  exact ⟨f,fun x y => (oldApp_iff f x y).symm.trans (hf x y)⟩

include hk in
private theorem k_value (n x : V) : KR n x ↔ x = a.k n := by
  rw [hk]
  exact ⟨fun h => k_unique h (oldK_spec _),fun h => h.symm ▸ oldK_spec _⟩

include ha hk in
private theorem row_value (n x : V) : Tag a.q n x ↔ x = a.row n := by
  constructor
  · rintro ⟨k,hk',hx⟩
    obtain rfl := (k_value a hk n k).mp hk'
    rw [Cascade.Algebra.row,ha]
    exact ((oldApp_iff _ _ _).mp hx).symm
  · rintro rfl
    refine ⟨_,(k_value a hk n _).mpr rfl,?_⟩
    rw [Cascade.Algebra.row,ha]
    exact (oldApp_iff _ _ _).mpr rfl

variable (N : Field V)
def Eligible (p x y : V) : Prop := Jump a N x y ∧ (x = a.e ∨ ∃ t, p ⋆ x = a.k t)

include ha hk in
private theorem lift_value (x y : V) :
    Lift N.D N.D a.q a.q a.e (a.row N.zero) x y ↔ ∃ t, x = a.k t ∧ Jump a N t y := by
  simp only [Lift,k_value a hk,row_value a ha hk]
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨n,r,m,d,hn,hr,hR,hm,rfl,rfl,rfl⟩)
    · exact ⟨a.e,rfl,Or.inl ⟨rfl,rfl⟩⟩
    · have hnm := (N.next r m hr).mp hm
      rw [hnm,← (N.raise n r hn hr).mp hR]
      exact ⟨_,rfl,Or.inr ⟨_,hn,rfl,rfl⟩⟩
  · rintro ⟨t,rfl,⟨rfl,rfl⟩ | ⟨n,hn,rfl,rfl⟩⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨n,n,N.succ n,a.row n,hn,hn,(N.raise n n hn hn).mpr rfl,
        (N.next n _ hn).mpr rfl,rfl,rfl,rfl⟩

include ha hk in
private theorem act_value (p x y : V) :
    Act N.D a.q a.e (a.row N.zero) p x y ↔ Eligible a N p x y := by
  simp only [Act,Good,k_value a hk,row_value a ha hk,oldApp_iff]
  unfold Eligible Jump
  apply and_congr
  · apply or_congr Iff.rfl
    constructor
    · rintro ⟨n,m,hn,hm,rfl,rfl⟩
      obtain rfl := (N.next n m hn).mp hm
      exact ⟨n,hn,rfl,rfl⟩
    · rintro ⟨n,hn,rfl,rfl⟩
      exact ⟨n,_,hn,(N.next n _ hn).mpr rfl,rfl,rfl⟩
  · apply or_congr Iff.rfl
    rw [ha]
    exact ⟨fun ⟨k,t,h,e⟩ => ⟨t,h.trans e⟩,fun ⟨t,h⟩ => ⟨_,t,h,rfl⟩⟩

include ha hk in
theorem getP :
    ∃ p, ∀ x y, p ⋆ x = y ↔ Extend (Adj a N) x x y := by
  refine represented a ha (fun x => x) ?_ (adj_det a N)
  obtain ⟨G,hG⟩ := pD.comprehension ![N.D,N.D,a.q,a.q,a.e,a.row N.zero]
  refine ⟨G,fun b => (hG b).trans ?_⟩
  change (∃ x y, Pr b x y ∧ Extend (Edge N.D N.D a.q a.q a.e (a.row N.zero)) x x y) ↔ _
  simp only [Extend,Edge,lift_value a ha hk N,Adj]

include ha hk in
theorem getF (p : V) :
    ∃ f, ∀ x y, f ⋆ x = y ↔ Extend (Eligible a N p) a.e x y := by
  refine represented a ha (fun _ => a.e) ?_ (fun x y z h k => jump_det a N x y z h.1 k.1)
  obtain ⟨G,hG⟩ := fD.comprehension ![N.D,a.q,a.e,a.row N.zero,p]
  refine ⟨G,fun b => (hG b).trans ?_⟩
  change (∃ x y, Pr b x y ∧ Extend (Act N.D a.q a.e (a.row N.zero) p) a.e x y) ↔ _
  simp only [Extend,act_value a ha hk N]

end
end CompactCount.Swap
#print axioms CompactCount.Swap.getP
#print axioms CompactCount.Swap.getF
