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

def maskD : SDef ![9,9,10,11,11,10] (fun _ _ v =>
    ∃ h y t, Pr (v 0) h y ∧ AppR (v 2) h t ∧
    (((h ≠ v 1 ∧ hits t (v 3) (v 4) (v 5)) ∧ y=t) ∨
     (¬ (h ≠ v 1 ∧ hits t (v 3) (v 4) (v 5)) ∧ y=v 1))) :=
  SDef.ex (τ:=![9,9,10,11,11,10]) 9 (SDef.ex 9 (SDef.ex 9
    ((prD.comp ![3,2,1] 1).and ((appD.comp ![5,2,0] 1).and
     ((((SDef.eq 2 4).not.and (hitsD.comp ![0,6,7,8] 0)).and (SDef.eq 1 0)).or
       (((SDef.eq 2 4).not.and (hitsD.comp ![0,6,7,8] 0)).not.and (SDef.eq 1 4)))))))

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

theorem filter (j w s q d : V) :
    ∃ f : V, ∀ h, f ⬝ h =
      if h ≠ j ∧ s ⬝ (q ⬝ oldK (w ⬝ h)) = d then w ⬝ h else j := by
  obtain ⟨F,hF⟩ := maskD.comprehension ![j,w,q,s,d]
  have graph (p : V) : p∈F ↔ ∃ h y, Pr p h y ∧
    y = if h ≠ j ∧ s ⬝ (q ⬝ oldK (w ⬝ h)) = d then w ⬝ h else j := by
    apply (hF p).trans
    change (∃ h y t, Pr p h y ∧ AppR w h t ∧
       (((h ≠ j ∧ hits t q s d) ∧ y=t) ∨ (¬ (h ≠ j ∧ hits t q s d) ∧ y=j))) ↔ _
    apply exists_congr
    intro h
    apply exists_congr
    intro y
    simp only [oldApp_iff,hits_iff]
    by_cases hit : h ≠ j ∧ s ⬝ (q ⬝ oldK (w ⬝ h)) = d <;> simp [hit]
  obtain ⟨f,hf⟩ := app_of_graph graph (fun _ => ⟨_,rfl⟩) (fun _ _ _ a b => a.trans b.symm)
  exact ⟨f,fun h => (hf _ _).mp (oldApp_spec _ _)⟩
end
end CompactCS
