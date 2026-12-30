import OldChart

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
open Classical FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFFn NFFn.NF188Finite
namespace CompactCount
open Swap
noncomputable section
variable {V : Type} [SetStructure V]
def bit (d r x t y : V) := (t ∈ x ∧ y=d) ∨ (t ∉ x ∧ y=r)
def packet (d r x u : V) :=
  ∀ t, (t ∈ x → AppR u t d) ∧ (t ∉ x → AppR u t r)
def bitD : SDef ![9,9,9,10] (fun _ _ v =>
    ∃ t y, Pr (v 0) t y ∧ bit (v 1) (v 2) (v 3) t y) :=
  SDef.ex (τ := ![9,9,9,10]) 9 (SDef.ex 9 ((prD.comp ![2,1,0] 1).and
    (((SDef.mem 1 5).and (SDef.eq 0 3)).or
     ((SDef.mem 1 5).not.and (SDef.eq 0 4)))))
def packetD : SDef ![10,9,9] (fun _ _ v =>
    ∃ x u, Pr (v 0) x u ∧ packet (v 1) (v 2) x u) :=
  SDef.ex (τ := ![10,9,9]) 10 (SDef.ex 10 ((prD.comp ![2,1,0] 2).and
    (SDef.all 9 (((SDef.mem 0 2).imp (appD.comp ![1,0,4] 1)).and
      ((SDef.mem 0 2).not.imp (appD.comp ![1,0,5] 1))))))

/-- In old application, reserve the values on the image of phi to store a graph. -/
def part (p q phi g u y : V) :=
  (∃ c k t, KR c k ∧ AppR p k y ∧ AppR q k t ∧ AppR p t u) ∨
  (∃ x, AppR phi x u ∧ AppR g x y)
def partD : SDef ![11,11,11,11,10,10] (fun _ _ v =>
    part (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) :=
  (SDef.ex (τ := ![11,11,11,11,10,10]) 9 (SDef.ex 10 (SDef.ex 10
    ((kD.comp ![2,1] 1).and ((appD.comp ![3,1,8] 2).and
      ((appD.comp ![4,1,0] 2).and (appD.comp ![3,0,7] 2))))))).or
  (SDef.ex 10 ((appD.comp ![3,0,5] 2).and (appD.comp ![4,0,6] 2)))
def selectD : SDef ![10,11,11,11,11] (fun _ _ v =>
    ∃ x y, Pr (v 0) x y ∧ Extend (part (v 1) (v 2) (v 3) (v 4)) x x y) :=
  SDef.ex (τ := ![10,11,11,11,11]) 10 (SDef.ex 10 ((prD.comp ![2,1,0] 2).and
    ((partD.comp ![3,4,5,6,1,0] 0).or
      ((SDef.ex 10 (partD.comp ![4,5,6,7,2,0] 0)).not.and (SDef.eq 0 1)))))

variable [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]
theorem reserve (d r : V) (ne : d ≠ r) :
    ∃ phi, Function.Injective (oldApp phi) ∧ ∀ x t, oldApp (oldApp phi x) t = d ∨ oldApp (oldApp phi x) t = r := by
  have total (x : V) : ∃ u, packet d r x u := by
    obtain ⟨G,hG⟩ := bitD.comprehension ![d,r,x]
    have tg (t : V) : ∃ y, bit d r x t y := by
      by_cases h : t ∈ x
      · exact ⟨d,Or.inl ⟨h,rfl⟩⟩
      · exact ⟨r,Or.inr ⟨h,rfl⟩⟩
    have det (t y z : V) : bit d r x t y → bit d r x t z → y=z := by
      by_cases h : t ∈ x <;> simp [bit,h] <;> grind
    obtain ⟨u,hu⟩ := app_of_graph (G:=bit d r x) hG tg det
    exact ⟨u,fun t => ⟨fun h => (hu _ _).mpr (Or.inl ⟨h,rfl⟩),fun h => (hu _ _).mpr (Or.inr ⟨h,rfl⟩)⟩⟩
  have det (x y z : V) (hy : packet d r x y) (hz : packet d r x z) : y=z := by
    apply app_ext
    intro t v h
    by_cases p : t ∈ x
    · rw [app_fun h ((hy t).1 p)]
      exact (hz t).1 p
    · rw [app_fun h ((hy t).2 p)]
      exact (hz t).2 p
  obtain ⟨G,hG⟩ := packetD.comprehension ![d,r]
  obtain ⟨phi,hp⟩ := app_of_graph (G:=packet d r) hG total det
  have a (x : V) := (hp x _).mp (oldApp_spec phi x)
  have f (x y : V) (e : oldApp phi x = oldApp phi y) (t : V) (h : t ∈ x) : t ∈ y := by
    by_contra g
    have b := (a x t).1 h
    rw [e] at b
    exact ne (app_fun b ((a y t).2 g))
  refine ⟨phi,fun {x y} e => nf_ext fun t => ⟨f x y e t,f y x e.symm t⟩,?_⟩
  intro x t
  by_cases e : t ∈ x
  · exact Or.inl ((oldApp_iff _ _ _).mp ((a x t).1 e))
  · exact Or.inr ((oldApp_iff _ _ _).mp ((a x t).2 e))

variable (a : Cascade.Algebra V) (ha : a.f = oldApp) (hk : a.k = oldK)
local infixl:70 " ⋆ " => a.f

def branch (p phi g u y : V) :=
  (∃ c, u = p ⋆ a.row c ∧ y = p ⋆ a.k c) ∨
  (∃ x, u = phi ⋆ x ∧ y = g ⋆ x)

include ha hk in
theorem graphJ (p phi g : V)
    (det : ∀ x y z, branch a p phi g x y → branch a p phi g x z → y=z) :
    ∃ j, ∀ x y, j ⋆ x = y ↔ Extend (branch a p phi g) x x y := by
  have link (x y : V) : part p a.q phi g x y ↔ branch a p phi g x y := by
    simp only [part,k_value a hk,oldApp_iff,branch,Cascade.Algebra.row,ha]
    grind
  refine represented a ha (fun x => x) ?_ det
  obtain ⟨G,hG⟩ := selectD.comprehension ![p,a.q,phi,g]
  refine ⟨G,fun b => (hG b).trans ?_⟩
  change (∃ x y, Pr b x y ∧ Extend (part p a.q phi g) x x y) ↔ _
  simp only [Extend,link]
end
end CompactCount
