import Gate42
import GateChain145
import CompactNF
import WeakCalibration

/-!
# The six rules and pure NF

Every model of NF has an extensional applicative structure with a
distinguished equality tester. The selector sends a row with a unique
hit to the constant function returning that hit. On all other rows the
selector is the identity. The resulting interpretation separates 0 and 1.

In the other direction the nonderivability of 2 lets us take a quotient
in which every pair splits. The calibrated tester in this quotient gives
the weak basis used in the interpretation of NF in functional NF.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace CompactPure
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


omit [SetStructure V] [Nonempty V] hT in
theorem exclude (m : Cascade.Base V) : ¬ Gate42.Generated 2 := by
  intro h
  apply Loose.reject m
  apply (Tiny.atom _ 0 1).mp
  exact Gate42.valid (Loose.real m) h

theorem upper (V : Type) [SetStructure V] [Nonempty V]
    [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙] : ¬ Gate42.Generated 2 := by
  obtain ⟨a,ha,_,_⟩ := oldAlgebra (Classical.arbitrary V)
  obtain ⟨j,sj⟩ := select a ha
  obtain ⟨m⟩ := Cascade.Algebra.make sj
  exact exclude m
end Upper

theorem refute (h : Gate42.Generated 2) : 𝗡𝗙 ⊢ (⊥ : Sentence ℒₛₑₜ) := by
  apply SetTheory.complete.{0}
  intro V _ _ m
  exact False.elim (upper V h)

open Loose (Pos sig liftRel)

/-- Every pair of positive codes eventually receives a decision. -/
theorem saturated (no : ¬ Gate42.Generated 2) :
    ∃ w : Rising145.Stage sig, ∀ a b, Rising.Split sig w.rel a b := by
  have n : ¬Fresh.tr Gate42.rel 0 1 := by
    unfold Fresh.tr
    rw [Fresh.mz,Fresh.mo]
    exact no
  have raw : Weak.Rules (Fresh.tr Gate42.rel) := Weak.fromRaw Gate42.rows
  let c := Weak.cg raw
  let e := Weak.laws raw
  let init : Rising145.Stage sig :=
    ⟨liftRel (Fresh.tr Gate42.rel),c,e,Rising.distinct c e (Weak.proper raw n)⟩
  obtain ⟨w,_,tot⟩ := init.saturate Gate45.pairAt Gate45.covers
  exact ⟨w,tot⟩

theorem consistent (h : ¬ Gate42.Generated 2) : Entailment.Consistent 𝗡𝗙 := by
  obtain ⟨w,z⟩ := saturated h
  let V := w.cong.Space
  let m := w.cong.model w.laws
  let e := w.cong.pass w.laws
  let S : NF188.Relabel.Basis V :=
    ⟨m.f,m.k,m.b,e.k,fun u v x => e.b x u v,fun h => Rising.extensional e h⟩
  let a := Rising.eye m
  let W := Rising.W m a (Rising.K m a)
  let J := Rising.T m a a
  have checks := w.cong.calibrated w.laws w.sep z
  exact NF196.Weak.consistent S W J checks.1 checks.2

theorem calibration : Gate42.Generated 2 ↔ (𝗡𝗙 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  ⟨refute, fun h => Classical.byContradiction fun hn =>
    Entailment.consistent_iff_unprovable_bot.mp (consistent hn) h⟩

#print axioms refute
#print axioms consistent
#print axioms calibration
end
end CompactPure
