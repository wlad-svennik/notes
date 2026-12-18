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

def hits (t j s q r d : V) : Prop :=
  ∃ x b k h, AppR t j x ∧ AppR s x b ∧ KR b k ∧ AppR q k h ∧ AppR r h d

def hitsD : SDef ![9,8,9,10,10,9] (fun _ _ v =>
    hits (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) :=
  SDef.ex (τ:=![9,8,9,10,10,9]) 8 (SDef.ex 8 (SDef.ex 9 (SDef.ex 9
    ((appD.comp ![4,5,3] 0).and ((appD.comp ![6,3,2] 0).and
      ((kD.comp ![2,1] 0).and ((appD.comp ![7,1,0] 1).and (appD.comp ![8,0,9] 1))))))))

def maskD : SDef ![9,9,10,8,9,10,10,9] (fun _ _ v =>
    ∃ h y t, Pr (v 0) h y ∧ AppR (v 2) h t ∧
    (((h ≠ v 1 ∧ hits t (v 3) (v 4) (v 5) (v 6) (v 7)) ∧ y=t) ∨
     (¬ (h ≠ v 1 ∧ hits t (v 3) (v 4) (v 5) (v 6) (v 7)) ∧ y=v 1))) :=
  SDef.ex (τ:=![9,9,10,8,9,10,10,9]) 9 (SDef.ex 9 (SDef.ex 9
    ((prD.comp ![3,2,1] 1).and ((appD.comp ![5,2,0] 1).and
     ((((SDef.eq 2 4).not.and (hitsD.comp ![0,6,7,8,9,10] 0)).and (SDef.eq 1 0)).or
       (((SDef.eq 2 4).not.and (hitsD.comp ![0,6,7,8,9,10] 0)).not.and (SDef.eq 1 4)))))))

variable [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]

theorem hits_iff (t j s q d : V) :
    hits t j s q s d ↔ s ⬝ (q ⬝ oldK (s ⬝ (t ⬝ j))) = d := by
  constructor
  · rintro ⟨x,b,k,h,hx,hb,hk,hh,hd⟩
    obtain rfl := (oldApp_iff _ _ _).mp hx
    obtain rfl := (oldApp_iff _ _ _).mp hb
    obtain rfl := k_unique hk (oldK_spec _)
    obtain rfl := (oldApp_iff _ _ _).mp hh
    exact ((oldApp_iff _ _ _).mp hd)
  · rintro rfl
    exact ⟨_,_,_,_,oldApp_spec _ _,oldApp_spec _ _,oldK_spec _,oldApp_spec _ _,oldApp_spec _ _⟩

theorem filter (j w s q d : V) :
    ∃ f : V, ∀ h, f ⬝ h =
      if h ≠ j ∧ s ⬝ (q ⬝ oldK (s ⬝ ((w ⬝ h) ⬝ j))) = d then w ⬝ h else j := by
  obtain ⟨F,hF⟩ := maskD.comprehension ![j,w,j,s,q,s,d]
  have graph (p : V) : p∈F ↔ ∃ h y, Pr p h y ∧
    y = if h ≠ j ∧ s ⬝ (q ⬝ oldK (s ⬝ ((w ⬝ h) ⬝ j))) = d then w ⬝ h else j := by
    apply (hF p).trans
    change (∃ h y t, Pr p h y ∧ AppR w h t ∧
       (((h ≠ j ∧ hits t j s q s d) ∧ y=t) ∨ (¬ (h ≠ j ∧ hits t j s q s d) ∧ y=j))) ↔ _
    apply exists_congr
    intro h
    apply exists_congr
    intro y
    simp only [oldApp_iff,hits_iff]
    by_cases hit : h ≠ j ∧ s ⬝ (q ⬝ oldK (s ⬝ ((w ⬝ h) ⬝ j))) = d <;> simp [hit]
  obtain ⟨f,hf⟩ := app_of_graph graph (fun _ => ⟨_,rfl⟩) (fun _ _ _ a b => a.trans b.symm)
  exact ⟨f,fun h => (hf _ _).mp (oldApp_spec _ _)⟩
end
end CompactCS
