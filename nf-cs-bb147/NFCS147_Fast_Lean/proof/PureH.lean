import ReadLift
import NFCSMembershipCS
import CompactNF
import DiagonalCS
import Correspondence
import Ready133

/- The first-order parts use the verified interpretation in the NF+CS release.
The numeral in the literal machine is separately bound to the printed table. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace CompactCS
open Classical
open NFFn NFFn.NF188Finite DirectTranslation
open JensenNFU.TFm (scons scons_zero scons_succ)
noncomputable section

section Upper
variable {V : Type} [SetStructure V]

def point (e f x : V) : Prop :=
  AppR f x e ∧ ∀ y, AppR f y e → x = y

def chooseGraph (e f g : V) : Prop :=
  (∃ x, point e f x ∧ KR x g) ∨ ((¬∃ x, point e f x) ∧ g=f)

def pointN {γ : Nat → Nat} (e f x : Nat)
    (he : γ e = 11) (hf : γ f = 12) (hx : γ x = 11) :
    NDef γ (fun _ _ a => point (a e) (a f) (a x)) :=
  let atX := NDef.ofS (γ:=γ) appD ![f,x,e] 3 (fun i => by fin_cases i <;> simp [hf,hx,he])
  let atY := NDef.ofS (γ:=scons 11 γ) appD ![f+1,0,e+1] 3 (fun i => by fin_cases i <;> simp [hf,he])
  let eqXY := NDef.ofS (γ:=scons 11 γ) (SDef.eq (τ:=![11,11]) 0 1) ![x+1,0] 0
    (fun i => by fin_cases i <;> simp [hx])
  (atX.and (NDef.all 11 (atY.imp eqXY))).congr (fun _ _ _ => Iff.rfl)

def chooseN {γ : Nat → Nat} (e f g : Nat)
    (he : γ e = 11) (hf : γ f = 12) (hg : γ g = 12) :
    NDef γ (fun _ _ a => chooseGraph (a e) (a f) (a g)) :=
  let hit := pointN (γ:=scons 11 γ) (e+1) (f+1) 0 he hf rfl
  let k := NDef.ofS (γ:=scons 11 γ) kD ![0,g+1] 3 (fun i => by fin_cases i <;> simp [hg])
  let eqGF := NDef.ofS (γ:=γ) (SDef.eq (τ:=![12,12]) 0 1) ![g,f] 0
    (fun i => by fin_cases i <;> simp [hg,hf])
  ((NDef.ex 11 (hit.and k)).or ((NDef.ex 11 hit).not.and eqGF)).congr (fun _ _ _ => Iff.rfl)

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

theorem select (a : Cascade.Algebra V) (ha : a.f = oldApp) : ∃ j, a.Select j := by
  have pt (x y : V) : a.UniquePoint x y ↔ point a.e x y := by
    simp only [Cascade.Algebra.UniquePoint,point,ha,oldApp_iff]
  have law (f g : V) : a.Graph f g ↔ chooseGraph a.e f g := by
    have const (x : V) : (∀ y, a.f g y = x) ↔ KR x g := by
      constructor
      · intro h y z
        rw [oldApp_iff,← ha,h,eq_comm]
      · intro h y
        rw [ha]
        exact (h _ _).mp (oldApp_spec _ _)
    simp only [Cascade.Algebra.Graph,chooseGraph,pt,const]
  obtain ⟨G,hG⟩ := (NDef.ex (γ:=scons 12 (fun _ => 11)) 12 (NDef.ex 12
    ((NDef.ofS prD ![2,1,0] 4 (fun i => by fin_cases i <;> rfl)).and
     (chooseN 3 1 0 rfl rfl rfl)))).comprehension (fun _ => a.e)
  obtain ⟨j,hj⟩ := app_of_graph (G:=chooseGraph a.e) hG
    (fun f => (a.total f).imp (fun _ => (law _ _).mp))
    (fun f g h x y => a.func f g h ((law f g).mpr x) ((law f h).mpr y))
  refine ⟨j,fun f => (law _ _).mpr ((hj _ _).mp ?_)⟩
  rw [ha]
  exact oldApp_spec _ _

/-- The selector graph depends only on application and the identity.
One may pick it before specifying the value returned by a failed test. -/
theorem markedAlgebra :
    ∃ (a : Cascade.Algebra V) (j : V), a.f = oldApp ∧ a.k = oldK ∧ a.n = j ∧ a.Select j := by
  obtain ⟨b,hb,_,_⟩ := oldAlgebra (Classical.arbitrary V)
  obtain ⟨j,hj⟩ := select b hb
  obtain ⟨a,ha,hk,hn⟩ := oldAlgebra j
  have same : a.f = b.f := ha.trans hb.symm
  have ee : a.e = b.e := by
    apply a.ext
    intro x
    rw [a.identity,same,b.identity]
  refine ⟨a,j,ha,hk,hn,?_⟩
  unfold Cascade.Algebra.Select Cascade.Algebra.Graph Cascade.Algebra.UniquePoint
  rw [same,ee]
  exact hj

theorem upper (cs : NFCS.Pure.CS V) : ¬Gate42.Generated 2 := by
  obtain ⟨a,j,ha,hk,hn,hj⟩ := markedAlgebra (V:=V)
  exact DiagonalCS.upper a j hj (readSingleLaw cs a ha hk j hj hn)
end Upper

theorem refute (h : Gate42.Generated 2) : 𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ) := by
  apply SetTheory.complete.{0}
  intro V _ _ m
  letI : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙 :=
    models_theory_iff.mpr fun σ hσ => models_theory_iff.mp m σ (Or.inl hσ)
  have cs := models_theory_iff.mp m Axiom.cantorianSets (Or.inr rfl)
  exact False.elim (upper (NFCS.Pure.chartCS_of_membershipCS (models_cantorianSets_iff.mp cs)) h)

end
end CompactCS

#print axioms CompactCS.refute
