import FiberModel
import WeakCalibration
import CountSet

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open JensenNFU.TFm (scons)
namespace FFL.FirstOrder.FNF
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
noncomputable section
variable {M : Type} [Tarski.Structure ℒλ M] [Tarski.Structure.Eq ℒλ M] [Nonempty M]
  [hM : M↓[ℒλ] ⊧* 𝗙𝗡𝗙]
local infixl:70 " ⬝ " => App

/-- A tester row is represented one type higher, via the constant operation. -/
def SelectedFiber (H : M → M) (j : M) := ∀ s : M, (∀ t y, (s ⬝ t) ⬝ y = (s ⬝ t) ⬝ s) → ∃ u D,
  IsSet D ∧ CountSet.Strong D ∧
  ∀ z, Mem z D ↔ (∃ t, s ⬝ t = z) ∧ Fiber.test App H j s z = s ⬝ u

private theorem makeDomain (s L d : M) : ∃ D, IsSet D ∧
    ∀ z, Mem z D ↔ ∃ t k h, s ⬝ t = z ∧
      (∀ u, k ⬝ u = z) ∧ L ⬝ k = h ∧ s ⬝ h = d := by
  exact (BT.ex (Γ := [1,2,3,3,2]) 1 (BT.ex 2 (BT.ex 2
    ((BT.app 4 2 3 1 rfl rfl rfl).and ((BT.all 1 (BT.app 2 0 4 1 rfl rfl rfl)).and
      ((BT.app 5 1 0 2 rfl rfl rfl).and (BT.app 6 0 7 2 rfl rfl rfl))))))).set
    (scons s (scons L (scons s (fun _ => d))))

/-- The tester gives the value of a constant function. Rebuilding that
    function puts it at the same type as the singleton in the second slot. -/
private theorem makeGraph (s w D : M) : ∃ G, IsSet G ∧
    ∀ p, Mem p G ↔ ∃ t z k a b, s ⬝ t = z ∧ Mem z D ∧
      w ⬝ t = k ∧ (∀ u, a ⬝ u = k) ∧ b = sing z ∧ p = kp a b := by
  exact (BT.ex (Γ := [4,2,2,2]) 1 (BT.ex 1 (BT.ex 1 (BT.ex 2 (BT.ex 2
    ((BT.app 6 4 3 1 rfl rfl rfl).and ((BT.mem 3 8 1 rfl rfl).and
    ((BT.app 7 4 2 1 rfl rfl rfl).and ((BT.all 1 (BT.app 2 0 3 1 rfl rfl rfl)).and
    ((singB.sub [0,3] 1).and (kpB.sub [5,1,0] 2))))))))))).set
    (scons s (scons w (fun _ => D)))

theorem selector_strong (K H : M → M) (j L : M) (ka : ∀ x y, K x ⬝ y = x)
    (rep : ∀ x, L ⬝ K x = H x) (diag : ∀ x y, H x ⬝ x ⬝ y = y)
    (reads : ∀ s, ∃ u w, Fiber.Single App H j s u w) : SelectedFiber H j := by
  intro s constant
  obtain ⟨u,w,hw⟩ := reads s
  obtain ⟨D,hD,dom⟩ := makeDomain s L (s ⬝ u)
  have spec (z : M) : Mem z D ↔ (∃ t, s ⬝ t = z) ∧ Fiber.test App H j s z = s ⬝ u := by
    rw [dom]
    constructor
    · rintro ⟨t,k,_,e,hk,rfl,e'⟩
      have eq : k = K z := fn_ext hM (fun a => (hk a).trans (ka _ a).symm)
      rw [eq,rep] at e'
      exact ⟨⟨t,e⟩,e'⟩
    · rintro ⟨⟨t,e⟩,hz⟩
      exact ⟨t,K z,_,e,ka _,rfl,by rw [rep];exact hz⟩
  have matchAt (t : M) (h : Mem (s ⬝ t) D) : w ⬝ t = (s ⬝ t) ⬝ s := by
    have e := (spec _).mp h
    have a := hw t
    change H (s ⬝ u) ⬝ Fiber.test App H j s (s ⬝ t) ⬝ ((s ⬝ t) ⬝ s) = w ⬝ t at a
    rw [e.2,diag] at a
    exact a.symm
  obtain ⟨G,hG,g⟩ := makeGraph s w D
  refine ⟨u,D,hD,⟨G,hG,?_⟩,spec⟩
  intro p
  rw [g]
  constructor
  · rintro ⟨t,_,_,a,_,rfl,hz,rfl,hk,rfl,rfl⟩
    have eq : a = s ⬝ t := fn_ext hM (fun y =>
      (hk y).trans ((matchAt t hz).trans (constant t y).symm))
    exact ⟨_,hz,by rw [eq]⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨t,rfl⟩ := ((spec z).mp hz).1
    exact ⟨t,_,_,s ⬝ t,_,rfl,hz,rfl,fun y => (constant t y).trans (matchAt t hz).symm,rfl,rfl⟩
end
end FFL.FirstOrder.FNF
#print axioms FFL.FirstOrder.FNF.selector_strong
