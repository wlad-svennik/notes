import GridTail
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

def Find (f i Y v a : M) : Prop :=
  Mem a Y ∧ ∃ z, Ap i z v ∧ Tail f z a

def findB : BT [3,6,4,3,3] (fun e : Nat → M => Find (e 0) (e 1) (e 2) (e 3) (e 4)) :=
  (BT.mem 4 2 3 rfl rfl).and (BT.ex 3
    ((apB.sub [2,0,4] 3).and (tailB.sub [1,0,5] 0)))

def Decode (f i Y v a : M) :=
  Find f i Y v a ∨ ((¬ ∃ b, Find f i Y v b) ∧ a = emp)

theorem decodeGraph (f i Y : M) : ∃ r, ∀ v a, Ap r v a ↔ Decode f i Y v a := by
  have make : ∃ r, IsSet r ∧ ∀ p, Mem p r ↔
      ∃ v a, p = kp v a ∧ Decode f i Y v a := by
    exact (BT.ex (Γ := [5,3,6,4,3]) 3 (BT.ex 3 ((kpB.sub [2,1,0] 3).and
      ((findB.sub [3,4,5,1,0] 0).or
        ((BT.ex 3 (findB.sub [4,5,6,2,0] 0)).not.and (BT.eq 0 6 3 rfl rfl)))))).set
        (scons f (scons i (scons Y (fun _ => emp))))
  obtain ⟨r,_,hr⟩ := make
  refine ⟨r,fun v a => (hr _).trans ?_⟩
  constructor
  · rintro ⟨v',a',e,t⟩
    obtain ⟨rfl,rfl⟩ := kp_inj e
    exact t
  · exact fun h => ⟨_,_,rfl,h⟩

namespace Grid
variable {X : M} (A : Grid X)

structure Data where
  i : M
  r : M
  inj : Inj i A.Y (simg A.Y)
  code : ∀ v a, Ap r v a ↔ Decode A.f i A.Y v a

theorem data (h : Le X (simg X)) : Nonempty A.Data := by
  obtain ⟨i,hi⟩ := A.power h
  obtain ⟨r,hr⟩ := decodeGraph A.f i A.Y
  exact ⟨⟨i,r,hi,hr⟩⟩
variable {A} (C : A.Data)

theorem Data.pre {a : M} (h : Mem a A.Y) : ∃ b, Ap C.i a (sing b) := by
  obtain ⟨v,hv⟩ := C.inj.tot a h
  obtain ⟨b,_,rfl⟩ := mem_simg.mp (C.inj.dom _ _ hv).2
  exact ⟨b,hv⟩

theorem Data.total (v : M) : ∃ a, Ap C.r v a := by
  by_cases h : ∃ b, Find A.f C.i A.Y v b
  · exact h.imp fun _ t => (C.code _ _).mpr (Or.inl t)
  · exact ⟨emp,(C.code _ _).mpr (Or.inr ⟨h,rfl⟩)⟩

theorem Data.range {v a : M} (h : Ap C.r v a) : Mem a A.Y := by
  rcases (C.code _ _).mp h with h|⟨_,rfl⟩
  · exact h.1
  · exact A.empty

theorem Data.unique {v a b : M} (h : Ap C.r v a) (k : Ap C.r v b) : a=b := by
  rcases (C.code _ _).mp h with h|⟨n,rfl⟩ <;> rcases (C.code _ _).mp k with k|⟨l,rfl⟩
  · obtain ⟨ha,z,hz,ta⟩ := h
    obtain ⟨hb,w,hw,tb⟩ := k
    obtain rfl := C.inj.inj _ _ _ hz hw
    exact A.tail_unique ha hb ta tb
  · exact (l ⟨a,h⟩).elim
  · exact (n ⟨b,k⟩).elim
  · rfl

theorem Data.decode {a z v : M} (ha : Mem a A.Y) (p : Ap C.i z v)
    (h : Tail A.f z a) : Ap C.r v a :=
  (C.code v a).mpr (Or.inl ⟨ha,z,p,h⟩)
end Grid
end
end FFL.FirstOrder.FNF.FiberShift
