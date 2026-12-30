import DecodeShift
import LiftRealization
import FiberLogic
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

def Value (Y i r j q t a : M) : Prop :=
  (Mem t Y ∧ Ap i t (sing a)) ∨ (¬Mem t Y ∧ Ap r (sing (j ⬝ t ⬝ q ⬝ q)) a)

private def valB : BT [2,1,3,5,4,3,1,0] (fun e : Nat → M =>
    (Mem (e 0) (e 2) ∧ Ap (e 3) (e 0) (sing (e 1))) ∨
    (¬Mem (e 0) (e 2) ∧ Ap (e 4) (sing (e 5 ⬝ e 0 ⬝ e 6 ⬝ e 7)) (e 1))) := by
  apply BT.congr (((BT.mem 0 2 2 rfl rfl).and
    (BT.ex 2 ((singB.sub [0,2] 1).and (apB.sub [4,1,0] 2)))).or
    ((BT.mem 0 2 2 rfl rfl).not.and (BT.ex 2 (BT.ex 1 (BT.ex 0 (BT.ex 1
      ((BT.app 9 4 3 2 rfl rfl rfl).and ((BT.app 3 10 2 1 rfl rfl rfl).and
       ((BT.app 2 11 1 0 rfl rfl rfl).and ((singB.sub [0,1] 0).and (apB.sub [8,0,5] 1)))))))))))
  intro e
  simp [scons,nth]

private theorem abstractValue (Y i r j q : M) :
    ∃ s, ∀ t b z, s ⬝ t ⬝ b ⬝ z = bool (∃ a, Value Y i r j q t a ∧ Mem z a) :=
  CountSet.curry3 (Γ:=[3,5,4,3,1,0]) (BT.ex 1
    ((valB.sub [3,0,4,5,6,7,8,9] 0).and (BT.mem 1 0 0 rfl rfl)))
    (scons Y (scons i (scons r (scons j (fun _ => q)))))

namespace Grid
variable {X : M} {A : Grid X} (C : A.Data)
theorem Data.outputs (j q t : M) : ∃ a, Value A.Y C.i C.r j q t a := by
  by_cases h : Mem t A.Y
  · exact (C.pre h).imp fun _ ha => Or.inl ⟨h,ha⟩
  · exact (C.total _).imp fun _ ha => Or.inr ⟨h,ha⟩

theorem Data.inside {j q t a : M} (h : Value A.Y C.i C.r j q t a) : Mem a A.Y := by
  rcases h with ⟨_,e⟩|⟨_,e⟩
  · exact mem_simg_sing.mp (C.inj.dom _ _ e).2
  · exact C.range e

theorem Data.det {j q t a b : M} (h : Value A.Y C.i C.r j q t a)
    (g : Value A.Y C.i C.r j q t b) : a=b := by
  rcases h with ⟨h,p⟩|⟨h,p⟩ <;> rcases g with ⟨g,r⟩|⟨g,r⟩
  · exact sing_inj (C.inj.func _ _ _ p r)
  · exact (g h).elim
  · exact (h g).elim
  · exact C.unique p r

theorem Data.realize (j q : M) (K : M → M) (ka : ∀ x y, K x ⬝ y = x) :
    ∃ s, ∀ t a, Value A.Y C.i C.r j q t a → s ⬝ t = K a := by
  obtain ⟨s,hs⟩ := abstractValue A.Y C.i C.r j q
  refine ⟨s,fun t a ha => fn_ext hM fun b => fn_ext hM fun z => ?_⟩
  rw [hs,ka,CountSet.characteristic_mem _ _ (mem_pow.mp (C.inside ha)).1]
  exact bool_congr ⟨fun ⟨v,hv,hz⟩ => (C.det hv ha) ▸ hz,fun hz => ⟨a,ha,hz⟩⟩

include C in
theorem Data.selector (K H : M → M) (j : M) (ka : ∀ x y, K x ⬝ y = x)
    (extract : ∀ x, j ⬝ H x = K x) (eq : ∀ x, H x ⬝ x = TT) :
    ∃ s, (∀ t, ∃ a, Mem a A.Y ∧ s ⬝ t = K a) ∧
      (∀ z p, Mem z A.Y → Mem p A.Y → s ⬝ z = s ⬝ p → z = p) ∧
      (∀ z a, Mem z A.Y → Mem a A.Y → Tail A.f z a →
        Fiber.test App H j s (s ⬝ z) = K a) := by
  obtain ⟨s,hs⟩ := C.realize j j K ka
  have get (b a : M) (h : Ap C.r (sing b) a) : s ⬝ H (K b) = K a := by
    apply hs
    refine Or.inr ⟨A.excludes (k:=K b) (fun t => (ka _ _).trans (ka _ _).symm) (eq _),?_⟩
    rw [extract,ka,ka]
    exact h
  refine ⟨s,?_,?_,?_⟩
  · intro t
    obtain ⟨a,ha⟩ := C.outputs j j t
    exact ⟨a,C.inside ha,hs _ _ ha⟩
  · intro z p hz hp e
    obtain ⟨b,hb⟩ := C.pre hz
    obtain ⟨d,hd⟩ := C.pre hp
    rw [hs z b (Or.inl ⟨hz,hb⟩),hs p d (Or.inl ⟨hp,hd⟩)] at e
    have h := congrArg (fun v => v ⬝ j) e
    change K b ⬝ j = K d ⬝ j at h
    rw [ka,ka] at h
    subst d
    exact C.inj.inj _ _ _ hb hd
  · intro z a hz ha tail
    obtain ⟨b,hb⟩ := C.pre hz
    have e := hs z b (Or.inl ⟨hz,hb⟩)
    unfold Fiber.test
    rw [e]
    exact get _ a (C.decode ha hb tail)
end Grid
end
end FFL.FirstOrder.FNF.FiberShift
