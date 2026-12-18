import IndexLift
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

structure Grid (X : M) where
  N : M
  e : M
  f : M
  P : M
  lift : Le N (simg N)
  zero : Mem e N
  step : Inj f N N
  miss : ∀ n, ¬Ap f n e
  pair : ∀ z, Mem z P ↔ ∃ n x, Mem n N ∧ Mem x X ∧ z = kp n x

theorem grid (X : M) : Nonempty (Grid X) := by
  let C := FunctionCut.model (M:=M)
  let : Fact C.Infinity := ⟨FunctionCut.infinity⟩
  have isSet {x : M} (h : IsSet x) : C.isSet x := h
  have one (a : M) : C.sing a = sing a := C.ext (C.sing_isSet a) (isSet isSet_sing)
    (fun _ => C.mem_sing.trans mem_sing.symm)
  have pair (a b : M) : C.up a b = upr a b := C.ext (C.up_isSet a b) (isSet isSet_upr)
    (fun _ => C.mem_up.trans mem_upr.symm)
  have op (a b : M) : C.op a b = kp a b := by simp only [NFUCut.Model.op,kp,one,pair]
  obtain ⟨f,_,h⟩ := C.naturals_dedekind
  have ap (x y) : Ap f x y ↔ C.mem x C.nat ∧ C.succ x = y := by
    unfold Ap
    rw [← op]
    exact h.graph x y
  obtain ⟨P,_,hp⟩ := (BT.ex (Γ:=[2,1,1]) 0 (BT.ex 0
    ((BT.mem 1 3 0 rfl rfl).and ((BT.mem 0 4 0 rfl rfl).and (kpB.sub [2,1,0] 0))))).set
    (scons C.nat (fun _ => X))
  refine ⟨⟨C.nat,C.zero,f,P,index_lift,h.seed,⟨?_,?_,?_,?_⟩,?_,hp⟩⟩
  · intro x y a
    obtain ⟨hx,rfl⟩ := (ap _ _).mp a
    exact ⟨hx,h.maps x hx⟩
  · intro x hx
    exact ⟨_,(ap _ _).mpr ⟨hx,rfl⟩⟩
  · intro x y z a b
    exact ((ap _ _).mp a).2.symm.trans ((ap _ _).mp b).2
  · intro x y z a b
    obtain ⟨hx,rfl⟩ := (ap _ _).mp a
    obtain ⟨hy,t⟩ := (ap _ _).mp b
    exact h.injective x y hx hy t.symm
  · intro n a
    obtain ⟨hn,t⟩ := (ap _ _).mp a
    exact h.misses n hn t

variable {X : M} (A : Grid X)
theorem Grid.product (hx : Le X (simg X)) : Le A.P (simg A.P) := by
  obtain ⟨f,hf⟩ := A.lift
  obtain ⟨g,hg⟩ := hx
  let R := fun a b => ∃ n x t u v w p, a = kp n x ∧ Ap f n t ∧ Ap g x u ∧
    t = sing v ∧ u = sing w ∧ p = kp v w ∧ b = sing p
  refine le_of_rel (t:=3) (Γ:=[4,4])
    (BT.ex 1 (BT.ex 1 (BT.ex 1 (BT.ex 1 (BT.ex 0 (BT.ex 0 (BT.ex 2
      ((kpB.sub [7,6,5] 1).and ((apB.sub [9,6,4] 1).and ((apB.sub [10,5,3] 1).and
       ((singB.sub [4,2] 0).and ((singB.sub [3,1] 0).and
        ((kpB.sub [0,2,1] 0).and (singB.sub [8,0] 2))))))))))))))
    (scons f (fun _ => g)) R (fun _ _ => Iff.rfl) ?_ ?_ ?_ ?_
  · rintro _ _ ⟨n,x,_,_,v,w,_,rfl,a,b,rfl,rfl,rfl,rfl⟩
    obtain ⟨hn,hv⟩ := hf.dom _ _ a
    obtain ⟨hx',hw⟩ := hg.dom _ _ b
    exact ⟨(A.pair _).mpr ⟨_,_,hn,hx',rfl⟩,mem_simg_sing.mpr
      ((A.pair _).mpr ⟨_,_,mem_simg_sing.mp hv,mem_simg_sing.mp hw,rfl⟩)⟩
  · intro p hp
    obtain ⟨n,x,hn,hx',rfl⟩ := (A.pair _).mp hp
    obtain ⟨t,a⟩ := hf.tot n hn
    obtain ⟨u,b⟩ := hg.tot x hx'
    obtain ⟨v,_,rfl⟩ := mem_simg.mp (hf.dom _ _ a).2
    obtain ⟨w,_,rfl⟩ := mem_simg.mp (hg.dom _ _ b).2
    exact ⟨_,n,x,_,_,v,w,_,rfl,a,b,rfl,rfl,rfl,rfl⟩
  · rintro _ _ _ ⟨n,x,_,_,v,w,_,rfl,a,b,rfl,rfl,rfl,rfl⟩
      ⟨n',x',_,_,v',w',_,eq,c,d,rfl,rfl,rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := kp_inj eq
    rw [sing_inj (hf.func _ _ _ a c),sing_inj (hg.func _ _ _ b d)]
  · rintro _ _ _ ⟨n,x,_,_,v,w,_,rfl,a,b,rfl,rfl,rfl,rfl⟩
      ⟨n',x',_,_,v',w',_,rfl,c,d,rfl,rfl,rfl,eq⟩
    obtain ⟨rfl,rfl⟩ := kp_inj (sing_inj eq)
    rw [hf.inj _ _ _ a c,hg.inj _ _ _ b d]

def Grid.Y := pow A.P
theorem Grid.power (hx : Le X (simg X)) : Le A.Y (simg A.Y) :=
  le_trans (le_pow (A.product hx)) (pow_simg_le _)
end
end FFL.FirstOrder.FNF.FiberShift
