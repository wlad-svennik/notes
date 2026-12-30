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

def three (x : M) := sing (sing (sing x))
theorem three_mem {x X : M} (h : Mem x X) : Mem (three x) (tower X 3) :=
  mem_simg_sing.mpr (mem_simg_sing.mpr (mem_simg_sing.mpr h))

theorem unpack_three {v X : M} (h : Mem v (tower X 3)) : ∃ x, Mem x X ∧ v = three x := by
  obtain ⟨y,h1,rfl⟩ := mem_simg.mp h
  obtain ⟨z,h2,rfl⟩ := mem_simg.mp h1
  obtain ⟨x,h3,rfl⟩ := mem_simg.mp h2
  exact ⟨x,h3,rfl⟩

/-- Insert x in the free first row and apply the selector itself.
    The selector is one-to-one on the grid, so three type lifts suffice. -/
def insertB : BT [3,3,1,3,0,3,4] (fun e : Nat → M =>
    ∃ x p, Mem x (e 2) ∧ e 0 = three x ∧ Push (e 3) (e 4) x (e 5) p ∧
       (e 6) ⬝ p = (e 1)) := by
  apply BT.congr (BT.ex 0 (BT.ex 3 ((BT.mem 1 4 0 rfl rfl).and
      ((BT.ex 1 (BT.ex 2 ((singB.sub [1,3] 0).and
       ((singB.sub [0,1] 1).and (singB.sub [4,0] 2))))).and
       ((pushB.sub [5,6,1,7,0] 0).and (BT.app 8 0 3 3 rfl rfl rfl))))))
  intro e
  simp [scons,nth,three]

theorem coverage (K H : M → M) (j : M) (ka : ∀ x y, K x ⬝ y = x)
    (extract : ∀ x, j ⬝ H x = K x) (eq : ∀ x, H x ⬝ x = TT)
    (X : M) (lift : Le X (simg X)) : Covered H j X := by
  obtain ⟨A⟩ := grid X
  obtain ⟨C⟩ := A.data lift
  obtain ⟨s,range,inj,test⟩ := C.selector K H j ka extract eq
  refine ⟨s,?_,?_⟩
  · intro t y
    obtain ⟨a,_,e⟩ := range t
    rw [e,ka,ka]
  intro u D _ hd
  obtain ⟨a,ha,out⟩ := range u
  let R (v w : M) := ∃ x p, Mem x X ∧ v = three x ∧ Push A.f A.e x a p ∧ s ⬝ p = w
  refine ⟨3,le_of_rel (t:=3) (Γ:=[1,3,0,3,4]) insertB
    (scons X (scons A.f (scons A.e (scons a (fun _ => s))))) R
    (fun _ _ => Iff.rfl) ?_ ?_ ?_ ?_⟩
  · rintro v w ⟨x,p,hx,rfl,hp,rfl⟩
    obtain ⟨h,tail⟩ := A.pushed hx ha hp
    exact ⟨three_mem hx,(hd _).mpr ⟨⟨p,rfl⟩,(test p a h ha tail).trans out.symm⟩⟩
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := unpack_three hv
    obtain ⟨p,hp⟩ := push A.f A.e x a
    exact ⟨s ⬝ p,x,p,hx,rfl,hp,rfl⟩
  · rintro v w b ⟨x,p,_,rfl,hp,rfl⟩ ⟨y,q,_,e,hq,rfl⟩
    obtain rfl := sing_inj (sing_inj (sing_inj e))
    rw [push_unique hp hq]
  · rintro v w b ⟨x,p,hx,rfl,hp,rfl⟩ ⟨y,q,hy,rfl,hq,g⟩
    obtain rfl := inj q p (A.pushed hy ha hq).1 (A.pushed hx ha hp).1 g
    exact congrArg three (A.first hp hq)

theorem all_injecting (K H : M → M) (j : M) (ka : ∀ x y, K x ⬝ y = x)
    (extract : ∀ x, j ⬝ H x = K x) (eq : ∀ x, H x ⬝ x = TT)
    (selected : SelectedFiber H j) (X : M) (lift : Le X (simg X)) : CountSet.Strong X :=
  of_covered selected (coverage K H j ka extract eq X lift)
#print axioms all_injecting
end
end FFL.FirstOrder.FNF.FiberShift
