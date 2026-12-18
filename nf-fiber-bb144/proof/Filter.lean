import Marked

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
open Classical FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFFn NFFn.NF188Finite Hin
namespace CompactCS
noncomputable section
variable {V : Type} [SetStructure V]
local infixl:70 " ⬝ " => oldApp

def hits (t q r d : V) : Prop :=
  ∃ k h, KR t k ∧ AppR q k h ∧ AppR r h d

def hitsD : SDef ![9,11,11,10] (fun _ _ v =>
    hits (v 0) (v 1) (v 2) (v 3)) :=
  SDef.ex (τ:=![9,11,11,10]) 10 (SDef.ex 10
    ((kD.comp ![2,1] 1).and ((appD.comp ![3,1,0] 2).and (appD.comp ![4,0,5] 2))))

/-- Test the input and return an independently computed value on a hit. -/
def atInput (x s q r d : V) : Prop := ∃ t, AppR s x t ∧ hits t q r d

def inputD : SDef ![9,10,11,11,10] (fun _ _ v =>
    atInput (v 0) (v 1) (v 2) (v 3) (v 4)) :=
  SDef.ex (τ:=![9,10,11,11,10]) 9
    ((appD.comp ![2,1,0] 1).and (hitsD.comp ![0,3,4,5] 0))

def maskD : SDef ![9,9,10,10,11,11,10] (fun _ _ v =>
    ∃ h y, Pr (v 0) h y ∧
    ((atInput h (v 3) (v 4) (v 5) (v 6) ∧ AppR (v 2) h y) ∨
     (¬ atInput h (v 3) (v 4) (v 5) (v 6) ∧ y=v 1))) :=
  SDef.ex (τ:=![9,9,10,10,11,11,10]) 9 (SDef.ex 9
    ((prD.comp ![2,1,0] 1).and
     (((inputD.comp ![1,5,6,7,8] 0).and (appD.comp ![4,1,0] 1)).or
       ((inputD.comp ![1,5,6,7,8] 0).not.and (SDef.eq 0 3)))))

variable [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]

theorem hits_iff (t s q d : V) :
    hits t q s d ↔ s ⬝ (q ⬝ oldK t) = d := by
  constructor
  · rintro ⟨k,h,hk,hh,hd⟩
    obtain rfl := k_unique hk (oldK_spec _)
    obtain rfl := (oldApp_iff _ _ _).mp hh
    exact ((oldApp_iff _ _ _).mp hd)
  · rintro rfl
    exact ⟨_,_,oldK_spec _,oldApp_spec _ _,oldApp_spec _ _⟩

theorem input_iff (x s q d : V) :
    atInput x s q s d ↔ s ⬝ (q ⬝ oldK (s ⬝ x)) = d := by
  simp only [atInput,oldApp_iff,hits_iff]
  simp

theorem filter (j w s q d : V) :
    ∃ f : V, ∀ h, f ⬝ h =
      if s ⬝ (q ⬝ oldK (s ⬝ h)) = d then w ⬝ h else j := by
  obtain ⟨F,hF⟩ := maskD.comprehension ![j,w,s,q,s,d]
  have graph (p : V) : p∈F ↔ ∃ h y, Pr p h y ∧
    y = if s ⬝ (q ⬝ oldK (s ⬝ h)) = d then w ⬝ h else j := by
    apply (hF p).trans
    change (∃ h y, Pr p h y ∧
       ((atInput h s q s d ∧ AppR w h y) ∨ (¬atInput h s q s d ∧ y=j))) ↔ _
    apply exists_congr
    intro h
    apply exists_congr
    intro y
    simp only [oldApp_iff,input_iff]
    by_cases hit : s ⬝ (q ⬝ oldK (s ⬝ h)) = d <;> simp [hit,eq_comm]
  obtain ⟨f,hf⟩ := app_of_graph graph (fun _ => ⟨_,rfl⟩) (fun _ _ _ a b => a.trans b.symm)
  exact ⟨f,fun h => (hf _ _).mp (oldApp_spec _ _)⟩
end
end CompactCS
