import SwapGraph
import KRelabel
/- The NF selector and application construction follow the NFCS149 source. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace CompactCount
open Classical
open NFFn NFFn.NF188Finite DirectTranslation
open JensenNFU.TFm (scons scons_zero scons_succ)
noncomputable section

section Upper
variable {V : Type} [SetStructure V]

variable [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]

theorem oldAlgebra (n : V) :
    ∃ a : Cascade.Algebra V, a.f = oldApp ∧ a.k = oldK ∧ a.n = n := by
  let A : NF188.Relabel.Basis V := oldBasis
  obtain ⟨d,hd⟩ := NF188.Pure.four_labels V
  have ne : d 0 ≠ d 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (hd h)
  let e := NF188.Relabel.Syntax.val A A.B (fun _ => A.B) NF188.Relabel.Syntax.idT
  have E (x : V) : A.app e x=x := by
    open NF188.Relabel.Syntax in
      simp only [e,idT,con,val,kpow,valAtom,A.b_app,A.k_app]
  obtain ⟨q,hq⟩ := TaggedFixedPoint.exists_tester e (A.K n)
  have tested (x y : V) := ((hq (A.K x) _).mp (oldApp_spec q _) y _).mp (oldApp_spec (oldApp q (A.K x)) y)
  have ka (x y : V) : AppR (A.K x) y y ↔ x=y := by
    rw [oldApp_iff]; change A.app (A.K x) y=y ↔ x=y; rw [A.k_app]
  have on (x : V) : A.app (A.app q (A.K x)) x=e :=
    ((tested x x).resolve_right (fun z => z.1 ((ka x x).mpr rfl))).2
  have off (x y : V) (h : x≠y) : A.app (A.app q (A.K x)) y=A.K n :=
    ((tested x y).resolve_left (fun z => h ((ka x y).mp z.1))).2
  exact ⟨⟨A.app,A.K,A.B,q,e,n,⟨_,_,ne⟩,fun _ _ h => A.ext h,A.k_app,A.b_app,E,
    fun x u => by rw [on,E],fun x y h u => by rw [off x y h,A.k_app]⟩,rfl,rfl,rfl⟩

end Upper

section Patch
private def updateD : SDef ![8,9,8,8] (fun _ _ v =>
    ∃ x y, Pr (v 0) x y ∧ ((x = v 2 ∧ y = v 3) ∨ (x ≠ v 2 ∧ AppR (v 1) x y))) :=
  SDef.ex (τ := ![8,9,8,8]) 8 (SDef.ex 8 ((prD.comp ![2,1,0] 0).and
    (((SDef.eq 1 4).and (SDef.eq 0 5)).or
     ((SDef.eq 1 4).not.and (appD.comp ![3,1,0] 0)))))

variable {V : Type} [SetStructure V] [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]
local infixl:70 " ⬝ " => oldApp

theorem change_at (j g n : V) :
    ∃ J, J ⬝ g = n ∧ ∀ x, x ≠ g → J ⬝ x = j ⬝ x := by
  obtain ⟨G,hG⟩ := updateD.comprehension ![j,g,n]
  have graph (p : V) : p ∈ G ↔ ∃ x y, Pr p x y ∧ y = if x = g then n else j ⬝ x := by
    apply (hG p).trans
    change (∃ x y, Pr p x y ∧ ((x = g ∧ y = n) ∨ (x ≠ g ∧ AppR j x y))) ↔ _
    exact exists_congr fun x => exists_congr fun y => and_congr_right fun _ => by
      by_cases e : x = g <;> simp [e,oldApp_iff,eq_comm]
  obtain ⟨J,hJ⟩ := app_of_graph graph (fun x => ⟨_,rfl⟩) (fun _ _ _ f k => f.trans k.symm)
  have act (x : V) := (hJ x _).mp (oldApp_spec J x)
  exact ⟨J,by rw [act,ite_eq_left rfl],fun x ne => by rw [act,ite_eq_right ne]⟩

end Patch
end
end CompactCount
