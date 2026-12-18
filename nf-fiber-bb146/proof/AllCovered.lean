import ShiftSelector
import FiberCover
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

def four (x : M) := sing (sing (sing (sing x)))
theorem four_mem {x X : M} (h : Mem x X) : Mem (four x) (tower X 4) :=
  mem_simg_sing.mpr (mem_simg_sing.mpr (mem_simg_sing.mpr (mem_simg_sing.mpr h)))

theorem unpack_four {v X : M} (h : Mem v (tower X 4)) : ∃ x, Mem x X ∧ v = four x := by
  obtain ⟨y,h1,rfl⟩ := mem_simg.mp h
  obtain ⟨z,h2,rfl⟩ := mem_simg.mp h1
  obtain ⟨w,h3,rfl⟩ := mem_simg.mp h2
  obtain ⟨x,h4,rfl⟩ := mem_simg.mp h3
  exact ⟨x,h4,rfl⟩

def insertB : BT [4,4,1,3,0,3] (fun e : Nat → M =>
    ∃ x p, Mem x (e 2) ∧ e 0 = four x ∧ Push (e 3) (e 4) x (e 5) p ∧
       ∀ t, (e 1) ⬝ t = p) := by
  apply BT.congr (BT.ex 0 (BT.ex 3 ((BT.mem 1 4 0 rfl rfl).and
      ((BT.ex 1 (BT.ex 2 (BT.ex 3 ((singB.sub [2,4] 0).and
       ((singB.sub [1,2] 1).and ((singB.sub [0,1] 2).and (singB.sub [5,0] 3))))))).and
       ((pushB.sub [5,6,1,7,0] 0).and (BT.all 3 (BT.app 4 0 1 3 rfl rfl rfl)))))))
  intro e
  simp [scons,nth,four]

theorem coverage (K H : M → M) (j : M) (ka : ∀ x y, K x ⬝ y = x)
    (extract : ∀ x, j ⬝ H x = K x) (eq : ∀ x, H x ⬝ x = TT)
    (X : M) (lift : Le X (simg X)) : Covered H j X := by
  obtain ⟨A⟩ := grid X
  obtain ⟨C⟩ := A.data lift
  obtain ⟨s,range,get,test⟩ := C.selector K H j ka extract eq
  refine ⟨s,?_⟩
  intro u D _ hd
  obtain ⟨a,ha,out⟩ := range u
  have onto (x p : M) (hx : Mem x X) (hp : Mem p A.Y) : ∃ t, s ⬝ t = K p := by
    obtain ⟨v,hv⟩ := push A.f A.e x p
    obtain ⟨h,tail⟩ := A.pushed hx hp hv
    obtain ⟨b,hb⟩ := C.pre h
    exact ⟨_,get b p (C.decode hp hb tail)⟩
  let R (v w : M) := ∃ x p, Mem x X ∧ v = four x ∧ Push A.f A.e x a p ∧ ∀ t, w ⬝ t = p
  refine ⟨4,le_of_rel (t:=4) (Γ:=[1,3,0,3]) insertB
    (scons X (scons A.f (scons A.e (fun _ => a)))) R (fun _ _ => Iff.rfl) ?_ ?_ ?_ ?_⟩
  · rintro v w ⟨x,p,hx,rfl,hp,hw⟩
    obtain ⟨h,tail⟩ := A.pushed hx ha hp
    have val : w = K p := fn_ext hM (fun t => (hw t).trans (ka _ _).symm)
    rw [val]
    exact ⟨four_mem hx,(hd _).mpr ⟨onto x p hx h,(test p a h ha tail).trans out.symm⟩⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := unpack_four hv
    obtain ⟨p,hp⟩ := push A.f A.e x a
    exact ⟨K p,x,p,hx,rfl,hp,ka p⟩
  · rintro v w b ⟨x,p,_,rfl,hp,h⟩ ⟨y,q,_,e,hq,g⟩
    obtain rfl := sing_inj (sing_inj (sing_inj (sing_inj e)))
    obtain rfl := push_unique hp hq
    exact fn_ext hM (fun t => (h t).trans (g t).symm)
  · rintro v w b ⟨x,p,_,rfl,hp,h⟩ ⟨y,q,_,rfl,hq,g⟩
    obtain rfl := (h j).symm.trans (g j)
    exact congrArg four (A.first hp hq)

theorem all_injecting (K H : M → M) (j : M) (ka : ∀ x y, K x ⬝ y = x)
    (extract : ∀ x, j ⬝ H x = K x) (eq : ∀ x, H x ⬝ x = TT)
    (selected : SelectedFiber H j) (X : M) (lift : Le X (simg X)) : CountSet.Strong X :=
  of_covered selected (coverage K H j ka extract eq X lift)
#print axioms all_injecting
end
end FFL.FirstOrder.FNF.FiberShift
