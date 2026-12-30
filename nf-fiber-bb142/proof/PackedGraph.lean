import Marked

/-! A single reader. At h = H z, (j h) c is z at the lower type.
The singleton graph G raises that value to the type of h. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
open Classical FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFFn NFFn.NF188Finite Hin

namespace CompactCS
noncomputable section
variable {V : Type} [SetStructure V]
local infixl:70 " ⬝ " => oldApp

private def picked (h y j r c G s d : V) : Prop :=
  h ≠ j ∧ AppR s h d ∧ ∃ k x z, AppR r h k ∧ AppR k c x ∧ IsSing z x ∧ Rl G y z

private def pickedD : SDef ![9,9,9,10,8,12,10,9] (fun _ _ v =>
    picked (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) :=
  (SDef.eq (τ:=![9,9,9,10,8,12,10,9]) 0 2).not.and ((appD.comp ![6,0,7] 1).and
    (SDef.ex (τ:=![9,9,9,10,8,12,10,9]) 9 (SDef.ex 8 (SDef.ex 9
     ((appD.comp ![6,3,2] 1).and
      ((appD.comp ![2,7,1] 0).and
       ((isSingD.comp ![0,1] 8).and (rlD.comp ![8,4,0] 9))))))))

private def totalD : SDef ![9,9,10,8,12,10,9] (fun _ _ v =>
    ∃ h y, Pr (v 0) h y ∧
      (picked h y (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ∨
       (¬ ∃ t, picked h t (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) ∧ y=v 1)) :=
  SDef.ex (τ:=![9,9,10,8,12,10,9]) 9 (SDef.ex 9
   ((prD.comp ![2,1,0] 1).and
    ((pickedD.comp ![1,0,3,4,5,6,7,8] 0).or
      ((SDef.ex 9 (pickedD.comp ![2,0,4,5,6,7,8,9] 0)).not.and (SDef.eq 0 3)))))

variable [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]

theorem packedGraph (s j G : V)
    (hg : ∀ y z, Rl G y z ↔ (∃ x, s ⬝ x = y) ∧ IsSing z y) :
    ∃ w : V, w ⬝ j = j ∧ ∀ h, h ≠ j →
      (∃ a, s ⬝ a = ((j ⬝ h) ⬝ j)) →
      w ⬝ h = if s ⬝ h = s ⬝ j then (j ⬝ h) ⬝ j else j := by
  let P := fun h y => picked h y j j j G s (s ⬝ j)
  let x := fun h => (j ⬝ h) ⬝ j
  let ok := fun h => h ≠ j ∧ s ⬝ h = s ⬝ j ∧ ∃ a, s ⬝ a = x h
  have spec (h y : V) : P h y ↔ ok h ∧ y = x h := by
    constructor
    · rintro ⟨ne,hit,k,t,z,hk,ht,hz,gr⟩
      obtain rfl := (oldApp_iff _ _ _).mp hk
      obtain rfl := (oldApp_iff _ _ _).mp ht
      have gz := (hg _ _).mp gr
      have e : y = x h := sing_inj gz.2 hz
      exact ⟨⟨ne,(oldApp_iff _ _ _).mp hit,e ▸ gz.1⟩,e⟩
    · rintro ⟨⟨ne,hit,mem⟩,rfl⟩
      obtain ⟨z,hz⟩ := exists_sing (x h)
      exact ⟨ne,(oldApp_iff _ _ _).mpr hit,_,_,z,oldApp_spec _ _,oldApp_spec _ _,hz,
        (hg _ _).mpr ⟨mem,hz⟩⟩
  obtain ⟨F,hF⟩ := totalD.comprehension ![j,j,j,G,s,s ⬝ j]
  have graph (p : V) : p∈F ↔ ∃ h y, Pr p h y ∧ y = if ok h then x h else j := by
    apply (hF p).trans
    change (∃ h y, Pr p h y ∧ (P h y ∨ (¬ ∃ t, P h t) ∧ y=j)) ↔ _
    apply exists_congr
    intro h
    apply exists_congr
    intro y
    by_cases a : ok h <;> simp [spec,a]
  obtain ⟨w,hw⟩ := app_of_graph graph (fun h => ⟨_,rfl⟩) (fun _ _ _ f g => f.trans g.symm)
  have out (h : V) := (hw _ _).mp (oldApp_spec w h)
  refine ⟨w, ?_, ?_⟩
  · exact (out j).trans (ite_eq_right (fun e => e.1 rfl))
  · intro h ne mem
    rw [out]
    by_cases hit : s ⬝ h = s ⬝ j
    · rw [ite_eq_left (show ok h from ⟨ne,hit,mem⟩),ite_eq_left hit]
    · rw [ite_eq_right (show ¬ ok h from fun e => hit e.2.1),ite_eq_right hit]
end
end CompactCS
#print axioms CompactCS.packedGraph
