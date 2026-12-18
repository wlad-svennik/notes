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
def SelectedFiber (H : M → M) (j : M) := ∀ s : M, ∃ u D,
  IsSet D ∧ CountSet.Strong D ∧
  ∀ z, Mem z D ↔ (∃ t, s ⬝ t = z) ∧ Fiber.test App H j s z = s ⬝ u

private theorem makeDomain (s L d : M) : ∃ D, IsSet D ∧
    ∀ z, Mem z D ↔ ∃ t k h, s ⬝ t = z ∧
      (∀ u, k ⬝ u = z) ∧ L ⬝ k = h ∧ s ⬝ h = d := by
  exact (BT.ex (Γ := [1,2,3,3,2]) 1 (BT.ex 2 (BT.ex 2
    ((BT.app 4 2 3 1 rfl rfl rfl).and ((BT.all 1 (BT.app 2 0 4 1 rfl rfl rfl)).and
      ((BT.app 5 1 0 2 rfl rfl rfl).and (BT.app 6 0 7 2 rfl rfl rfl))))))).set
    (scons s (scons L (scons s (fun _ => d))))

private theorem makeGraph (s L w D : M) : ∃ G, IsSet G ∧
    ∀ p, Mem p G ↔ ∃ t z k h a b, s ⬝ t = z ∧ Mem z D ∧
      (∀ u, k ⬝ u = t) ∧ L ⬝ k = h ∧ w ⬝ h = a ∧ b = sing z ∧ p = kp a b := by
  exact (BT.ex (Γ := [4,2,3,3,2]) 1 (BT.ex 1 (BT.ex 2 (BT.ex 2 (BT.ex 2 (BT.ex 2
    ((BT.app 7 5 4 1 rfl rfl rfl).and ((BT.mem 4 10 1 rfl rfl).and
    ((BT.all 1 (BT.app 4 0 6 1 rfl rfl rfl)).and ((BT.app 8 3 2 2 rfl rfl rfl).and
    ((BT.app 9 2 1 2 rfl rfl rfl).and ((singB.sub [0,4] 1).and (kpB.sub [6,1,0] 2))))))))))))).set
    (scons s (scons L (scons w (fun _ => D))))

theorem selector_strong (K H : M → M) (j L : M) (ka : ∀ x y, K x ⬝ y = x)
    (rep : ∀ x, L ⬝ K x = H x) (diag : ∀ x y, H x ⬝ x ⬝ y = y)
    (reads : ∀ s, ∃ u w, Fiber.Single App H j s u w) : SelectedFiber H j := by
  intro s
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
  have matchAt (t : M) (h : Mem (s ⬝ t) D) : w ⬝ H t = s ⬝ t := by
    have e := (spec _).mp h
    have a := hw t
    change H (s ⬝ u) ⬝ Fiber.test App H j s (s ⬝ t) ⬝ (s ⬝ t) = w ⬝ H t at a
    rw [e.2,diag] at a
    exact a.symm
  obtain ⟨G,hG,g⟩ := makeGraph s L w D
  refine ⟨u,D,hD,⟨G,hG,?_⟩,spec⟩
  intro p
  rw [g]
  constructor
  · rintro ⟨t,_,k,_,_,_,rfl,hz,hk,rfl,rfl,rfl,rfl⟩
    have eq : k = K t := fn_ext hM (fun a => (hk a).trans (ka _ a).symm)
    exact ⟨_,hz,by rw [eq,rep,matchAt t hz]⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨t,rfl⟩ := ((spec z).mp hz).1
    exact ⟨t,_,K t,_,_,_,rfl,hz,ka _,rfl,rfl,rfl,by rw [rep,matchAt t hz]⟩
end
end FFL.FirstOrder.FNF
#print axioms FFL.FirstOrder.FNF.selector_strong
