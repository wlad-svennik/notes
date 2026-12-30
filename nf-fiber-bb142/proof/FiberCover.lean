import StrongFiber
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open JensenNFU.TFm (scons)
namespace FFL.FirstOrder.FNF
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section
variable {M : Type} [Tarski.Structure ℒλ M] [Tarski.Structure.Eq ℒλ M] [Nonempty M]
  [hM : M↓[ℒλ] ⊧* 𝗙𝗡𝗙]
local infixl:70 " ⬝ " => App

theorem strong_of_embeds {A B : M} (le : Le A B) (h : CountSet.Strong B) : CountSet.Strong A := by
  obtain ⟨f,hf⟩ := le
  obtain ⟨G,_,g⟩ := h
  have make : ∃ F, IsSet F ∧ ∀ p, Mem p F ↔ ∃ x y z b u r,
      Ap f x y ∧ Ap G y z ∧ z = sing b ∧ Ap f u b ∧ r = sing u ∧ p = kp x r := by
    exact (BT.ex (Γ := [3,4,4,3]) 1 (BT.ex 1 (BT.ex 1 (BT.ex 0 (BT.ex 0 (BT.ex 1
      ((apB.sub [7,5,4] 1).and ((apB.sub [8,4,3] 1).and
      ((singB.sub [3,2] 0).and ((apB.sub [9,1,2] 0).and
      ((singB.sub [0,1] 0).and (kpB.sub [6,5,0] 1)))))))))))).set
      (scons f (scons G (fun _ => f)))
  obtain ⟨F,hs,hspec⟩ := make
  refine ⟨F,hs,fun p => ?_⟩
  rw [hspec]
  constructor
  · rintro ⟨x,y,z,b,u,r,hxy,hyz,rfl,hub,rfl,rfl⟩
    obtain ⟨v,_,eq⟩ := (g _).mp hyz
    obtain ⟨rfl,e⟩ := kp_inj eq
    obtain rfl := sing_inj e
    obtain rfl := hf.inj _ _ _ hxy hub
    exact ⟨_,(hf.dom _ _ hxy).1,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hxy⟩ := hf.tot x hx
    exact ⟨x,y,sing y,y,x,sing x,hxy,(g _).mpr ⟨y,(hf.dom _ _ hxy).2,rfl⟩,rfl,hxy,rfl,rfl⟩

theorem strong_descent {A : M} (h : CountSet.Strong (simg A)) : CountSet.Strong A := by
  obtain ⟨G,_,g⟩ := h
  have make : ∃ F, IsSet F ∧ ∀ p, Mem p F ↔ ∃ x y z w,
      p = kp x y ∧ z = sing x ∧ w = sing y ∧ Ap G z w := by
    exact (BT.ex (Γ := [2,4]) 0 (BT.ex 0 (BT.ex 1 (BT.ex 1
      ((kpB.sub [4,3,2] 0).and ((singB.sub [1,3] 0).and
       ((singB.sub [0,2] 0).and (apB.sub [5,1,0] 1)))))))).set (fun _ => G)
  obtain ⟨F,hF,m⟩ := make
  refine ⟨F,hF,fun p => ?_⟩
  rw [m]
  constructor
  · rintro ⟨x,y,z,w,rfl,rfl,rfl,edge⟩
    obtain ⟨v,hv,eq⟩ := (g _).mp edge
    obtain ⟨rfl,h2⟩ := kp_inj eq
    exact ⟨x,mem_simg_sing.mp hv,by rw [sing_inj h2]⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,sing x,sing x,sing (sing x),rfl,rfl,rfl,(g _).mpr ⟨sing x,mem_simg_sing.mpr hx,rfl⟩⟩

def tower (X : M) : Nat → M
  | 0 => X
  | n+1 => simg (tower X n)

theorem strong_tower {A : M} (n : Nat) (h : CountSet.Strong (tower A n)) : CountSet.Strong A := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih (strong_descent h)

/-- Each target value has an internal fiber large enough to admit a lifted copy of X. -/
def Covered (H : M → M) (j X : M) := ∃ s : M, (∀ t y, (s ⬝ t) ⬝ y = (s ⬝ t) ⬝ s) ∧ ∀ u D : M, IsSet D →
    (∀ z, Mem z D ↔ (∃ t, s ⬝ t = z) ∧ Fiber.test App H j s z = s ⬝ u) →
    ∃ n, Le (tower X n) D

theorem of_covered {H : M → M} {j X : M} (h : SelectedFiber H j) (c : Covered H j X) :
    CountSet.Strong X := by
  obtain ⟨s,constant,cover⟩ := c
  obtain ⟨u,D,hD,strong,e⟩ := h s constant
  obtain ⟨n,le⟩ := cover u D hD e
  exact strong_tower n (strong_of_embeds le strong)
end
end FFL.FirstOrder.FNF
#print axioms FFL.FirstOrder.FNF.of_covered
