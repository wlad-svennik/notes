import ArgZero
import ReadSample
import GateChain145

/- A diagonal separating argument has no constraint when its two functions
are equal. Use it for the CS local witness instead. -/
namespace DiagonalCS
open Gate42 CountUp
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def LocalLaw {V : Type} (f : V → V → V) (k : V → V) (j : V) :=
  ∀ s, ∃ u v, ∀ x, RPRCore.readSample f k j s (f s u) = f s u → f v (k x) = f s x

def Single {V : Type} (f : V → V → V) (H : V → V) (j s w : V) :=
  let d := f s (f w j)
  let y := RPRCore.readSample f H j s d
  ∀ x, f (f (H d) y) (f s x) = f w (H x)

section Upper
variable {V : Type} (m : Cascade.Base V)
def chosen : Prop := ∀ s, Single m.ap m.H m.z s (m.w s s)
theorem realize (pick : chosen m) (x c : Nat) (px : 0<x) (p : 0<c) :
    Loose.truth m (left c x) (right c x) := by
  
    unfold Loose.truth Loose.val
    simp only [left,right,Gate42.guard,trial,upR,downP,argD,wit,Fresh.tst,
      Fresh.tag,Fresh.wh,Fresh.mi,Fresh.me,Fresh.mz]
    simp only [← Cascade.a_eq,← Cascade.h_eq]
    have hh (z) : Cascade.h z 0 = Cascade.H z := rfl
    have q := Fresh.mp p
    have pos (y) := Cascade.pl y q
    simp only [hh,Cascade.vap,Cascade.vh m _ (pos _),Cascade.vw m _ _ q,Cascade.vh m _ (Fresh.mp px),Cascade.vzero]
    exact pick (Loose.val m c) (Loose.val m x)

theorem exclude (pick : chosen m) : ¬Generated 2 := by
  intro h
  apply Loose.reject m
  apply (Tiny.atom _ 0 1).mp
  apply Gate42.valid (Loose.real m) _ h
  exact realize m pick

theorem upper (a : Cascade.Algebra V) (j : V) (sel : a.Select j)
    (localCS : ∀ s, ∃ w, Single a.f a.row j s w) : ¬Generated 2 := by
  classical
  obtain ⟨sep,hs⟩ := a.choice_w
  let w := fun x y => if x=y then (localCS x).choose else sep x y
  have hw (x y) : a.f x (w x y) = a.f y (w x y) → x=y := by
    by_cases eq : x=y
    · exact fun _ => eq
    · simpa only [w,ite_eq_right eq] using hs x y
  let M : Cascade.Base V := ⟨a.f,j,a.gen,a.n,a.k,a.row,w,
    Cascade.Algebra.fixed sel,Cascade.Algebra.distinct sel,a.ka,
    Cascade.Algebra.extract sel,a.action,a.diag,a.off,hw⟩
  refine exclude M ?_
  intro s
  change Single a.f a.row j s (w s s)
  simpa only [w,ite_eq_left rfl] using (localCS s).choose_spec
end Upper

section Lower
open Loose (Pos sig liftRel)
open Rising (Project)
def base := liftRel (Fresh.tr Gate42.rel)
theorem raw : Weak.Rules (Fresh.tr Gate42.rel) := Weak.fromRaw Gate42.rows
def slot (x : Pos) : Pos := ⟨Cascade.H x.val,Cascade.ph _⟩
def atZero (s : Pos) : Pos := ⟨Cascade.ap s.val 0,Cascade.pl _ s.property⟩
def sampleAt (s : Pos) := atZero (sig.h s s)
def second (s d : Pos) := sig.f s (atZero (sig.f (RPRCore.R sig.f slot s d) s))
def trialAt (s d : Pos) := RPRCore.R sig.f slot s (second s d)
theorem baseCS (s x : Pos) :
    let d := sig.f s (sampleAt s)
    base (sig.f (Rising.T sig (trialAt s d) d) (sig.f s x))
      (sig.f (sig.h s s) (slot x)) := by
  let d := sig.f s (sampleAt s)
  let y := trialAt s d
  let l := sig.f s x
  let r := sig.f (sig.h s s) (slot x)
  have e := Weak.testx raw y.property d.property
  have g := Weak.app raw e l.property
  refine Weak.cat raw g ?_
  refine ⟨g.right,r.property,?_⟩
  simp only [sampleAt,atZero,Fresh.tr,slot,Cascade.H,y,d,l,trialAt,second,RPRCore.R,
    Loose.sig,Cascade.a_eq,Cascade.h_eq,Fresh.me,Fresh.mi,Fresh.mz]
  exact Gate42.csrow _ _ (Fresh.mp x.property) (Fresh.mp s.property)

def Enhanced {V : Type} (m : Rising.Sig V) :=
  ∃ (H : V → V) (j : V), (∀ x, m.f j (H x) = m.k x) ∧
     (∀ x y, m.f (H x) y = Rising.T m y x) ∧ LocalLaw m.f H j

theorem lower (no : ¬ Generated 2) :
    ∃ w : Rising145.Stage sig, (∀ a b, Rising.Split sig w.rel a b) ∧
      Enhanced (w.cong.model w.laws) := by
  have n : ¬Fresh.tr Gate42.rel 0 1 := by
    unfold Fresh.tr
    rw [Fresh.mz,Fresh.mo]
    exact no
  let c := Weak.cg raw
  let e := Weak.laws raw
  let init : Rising145.Stage sig := ⟨base,c,e,Rising.distinct c e (Weak.proper raw n)⟩
  obtain ⟨w,inc,tot⟩ := init.saturate Gate45.pairAt Gate45.covers
  refine ⟨w,tot,?_⟩
  let m := w.cong.model w.laws
  let inj := w.cong.inj
  let j := inj ⟨Loose.j,Loose.pj⟩
  let H (x : w.cong.Space) := inj (slot (w.cong.rep x))
  have test (a b : Pos) : m.f (inj (slot a)) (inj b) = Rising.T m (inj b) (inj a) :=
    (w.cong.image (inc (a:=Rising.T sig b a) (b:=sig.f (slot a) b) (Weak.testx raw b.property a.property))).symm
  have action (x y) : m.f (H x) y = Rising.T m y x := by
    obtain ⟨b,rfl⟩ := w.cong.representative y
    exact (test (w.cong.rep x) b).trans (congrArg (Rising.T m (inj b)) (w.cong.repEq x))
  have point (a) : H (inj a) = inj (slot a) := by
    apply Rising.extensional (w.cong.pass w.laws)
    intro y
    obtain ⟨b,rfl⟩ := w.cong.representative y
    exact (action _ _).trans (test a b).symm
  have extract (x) : m.f j (H x) = m.k x := by
    obtain ⟨a,rfl⟩ := w.cong.representative x
    change m.f j (H (inj a)) = _
    rw [point]
    exact w.cong.image (inc (Weak.jh raw a.property))
  refine ⟨H,j,extract,action,?_⟩
  intro s
  obtain ⟨a,rfl⟩ := w.cong.representative s
  let z := sampleAt a
  refine ⟨w.cong.inj z,w.cong.inj (sig.h a a),?_⟩
  intro x hyp
  obtain ⟨b,rfl⟩ := w.cong.representative x
  have g := w.cong.image (inc (baseCS a b))
  let S := w.cong.inj a
  let W := w.cong.inj (sig.h a a)
  let X := w.cong.inj b
  let D := m.f S (w.cong.inj z)
  let Y := inj (trialAt a (sig.f a z))
  have hit : Y = D := by
    change RPRCore.readSample m.f H j (inj a) (inj (sig.f a z)) = D at hyp
    unfold RPRCore.readSample RPRCore.R at hyp
    rw [point] at hyp
    let b₀ := sig.f (RPRCore.R sig.f slot a (sig.f a z)) a
    have fix : inj (atZero b₀) = m.f (inj b₀) j :=
      w.cong.image (inc (Gate42.argZero b₀.property))
    change m.f (inj a) (H (m.f (inj a) (m.f (inj b₀) j))) = D at hyp
    rw [← fix] at hyp
    change m.f (inj a) (H (inj (second a (sig.f a z)))) = D at hyp
    rw [point] at hyp
    exact hyp
  change m.f (Rising.T m Y D) (m.f S X) = m.f W (inj (slot b)) at g
  rw [hit,(w.cong.pass w.laws).diag] at g
  change m.f W (H (inj b)) = m.f S X
  rw [point]
  exact g.symm
end Lower
#print axioms upper
#print axioms lower
end DiagonalCS
