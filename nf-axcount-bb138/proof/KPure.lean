import RowRelabel
import SwapKit
import KCode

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

end Upper

section Patch
private def updateD : SDef ![8,9,8,8] (fun _ _ v =>
    ∃ x y, Pr (v 0) x y ∧ ((x = v 2 ∧ y = v 3) ∨ (x ≠ v 2 ∧ AppR (v 1) x y))) :=
  SDef.ex (τ := ![8,9,8,8]) 8 (SDef.ex 8 ((prD.comp ![2,1,0] 0).and
    (((SDef.eq 1 4).and (SDef.eq 0 5)).or
     ((SDef.eq 1 4).not.and (appD.comp ![3,1,0] 0)))))

variable {V : Type} [SetStructure V] [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]
local infixl:70 " ⬝ " => oldApp

private theorem change_at (j g n : V) :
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

section Algebra
variable {W : Type} (a : Cascade.Algebra W) (j : W)
local infixl:70 " ⋆ " => a.f

/-- A function omitting identity has no unique preimage of identity. -/
private theorem sel_fix (sel : a.Select j) (f : W) (omitE : ∀ x, f ⋆ x ≠ a.e) :
    j ⋆ f = f :=
  a.func _ _ _ (sel f) (Or.inr ⟨fun ⟨x,p⟩ => omitE x p.1,rfl⟩)

private theorem generator_hit : a.gen ⋆ a.k a.e = a.e := by
  apply a.ext
  intro d
  rw [a.identity]
  apply a.ext
  intro z
  rw [a.action,a.ka,a.identity]

/-- The generator cannot be the identity, since it maps the constant
identity function to the identity itself. -/
private theorem generator_ne_eye : a.gen ≠ a.e := by
  intro eq
  have h := generator_hit a
  rw [eq,a.identity] at h
  exact a.diff _ h

/-- A tester row takes the identity value at exactly one input.
The counting map takes it at every tester row, hence has a different label. -/
private theorem row_ne_count (F : W) (rows : ∀ x, F ⋆ a.row x = a.e)
    (x : W) : a.row x ≠ F := by
  intro eq
  have same (y : W) : x = a.row y :=
    (a.special x).2 _ (by rw [eq,rows])
  obtain ⟨u,v,ne⟩ := a.nontrivial
  have h : a.row u = a.row v := (same u).symm.trans (same v)
  exact ne ((a.special u).2 _ (by rw [h]; exact (a.special v).1))

/-- Altering the selector at the counting label preserves row extraction. -/
private theorem patch (F : W) (sel : a.Select j) (rows : ∀ x, F ⋆ a.row x = a.e)
    (change : ∃ J, J ⋆ F = a.gen ∧ ∀ x, x ≠ F → J ⋆ x = j ⋆ x) :
    ∃ J, J ⋆ J = J ∧ J ≠ F ∧ (∀ x, J ⋆ a.row x = a.k x) ∧
      J ⋆ F = a.gen := by
  obtain ⟨J,hg,he⟩ := change
  have omitE (x : W) : J ⋆ x ≠ a.e := by
    by_cases eq : x = F
    · rw [eq,hg]
      exact generator_ne_eye a
    · rw [he _ eq]
      exact Cascade.Algebra.never sel x
  have different : J ≠ F := by
    intro eq
    exact omitE (a.row a.e) (by rw [eq,rows])
  refine ⟨J,(he J different).trans (sel_fix a j sel J omitE),different,?_,hg⟩
  intro x
  exact (he _ (row_ne_count a F rows x)).trans (Cascade.Algebra.extract sel x)

end Algebra

variable (a : Cascade.Algebra V) (j : V)
local infixl:70 " ⋆ " => a.f

/-- A point update in the original chart induces one in the relabelled chart. -/
private theorem relabel_change (ha : a.f = oldApp) (p : V)
    (ip : ∀ x, p ⋆ (p ⋆ x) = x) (fix : p ⋆ a.e = a.e) (F : V) :
    let b := KRelabel.algebra a p ip fix
    ∃ J, b.f J F = b.gen ∧ ∀ x, x ≠ F → b.f J x = b.f j x := by
  let b := KRelabel.algebra a p ip fix
  obtain ⟨J,hg,he⟩ := change_at (p ⋆ j) F b.gen
  rw [← ha] at hg he
  refine ⟨p ⋆ J,?_,?_⟩
  · change (p ⋆ (p ⋆ J)) ⋆ F = b.gen
    rw [ip,hg]
  · intro x ne
    change (p ⋆ (p ⋆ J)) ⋆ x = (p ⋆ j) ⋆ x
    rw [ip,he x ne]

/-- Counting provides a relabelled chart. Patching the selector once
makes its value on the counting label equal to the generator. -/
theorem upper (hc : JensenNFU.Counting (fun x y : V => x ∈ y)) : ¬Gate42.Generated 2 := by
  obtain ⟨a,ha,hk,_⟩ := oldAlgebra (Classical.arbitrary V)
  obtain ⟨j,sj⟩ := select a ha
  obtain ⟨N⟩ := field hc
  obtain ⟨p,f,ip,fix,step,zero,choice⟩ := swapKit a ha hk N
  let b := KRelabel.algebra a p ip fix
  let j' := KRelabel.changeChoose a p j
  let F := a.f p f
  obtain ⟨sel,can,_,rows⟩ := KRelabel.countRows a p ip fix j sj f step zero
  obtain ⟨J,self,diff,extract,nameG⟩ :=
    patch b j' F sel rows (relabel_change a j' ha p ip fix F)
  apply KCode.upper b J F self diff extract nameG can
  intro x
  have act : b.f F x = a.f f x := by
    change a.f (a.f p (a.f p f)) x = a.f f x
    rw [ip]
  rcases choice x with h|h
  · have eq : b.f F x = b.e := act.trans h
    rw [eq,b.identity]
  · have eq : b.f F x = b.k x := act.trans h
    rw [eq,b.ka]

end Patch

theorem refute (h : Gate42.Generated 2) : 𝗡𝗙𝗖 ⊢ (⊥ : Sentence ℒₛₑₜ) := by
  apply SetTheory.complete.{0}
  intro V _ _ m
  let _ : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙 :=
    models_theory_iff.mpr fun σ hσ => models_theory_iff.mp m σ (Or.inl hσ)
  have hc := models_theory_iff.mp m Axiom.counting (Or.inr rfl)
  exact False.elim (upper (models_counting_iff.mp hc) h)

end
end CompactCount

#print axioms CompactCount.refute
