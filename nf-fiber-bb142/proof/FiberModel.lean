import Convert
import ArgZero
import FiberLogic
import Covers
namespace Fiber
open Gate42 CountUp
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

section Lower
open Loose (Pos sig liftRel)
open Rising (Project)
def base := liftRel (Fresh.tr Gate42.rel)
theorem raw : Weak.Rules (Fresh.tr Gate42.rel) := Weak.fromRaw Gate42.rows
def slotTag (x : Pos) : Pos := ⟨Cascade.H x.val,Cascade.ph _⟩
def readerAt (s : Pos) := sig.h s s
def sampleAt (s : Pos) : Pos := ⟨Cascade.ap (readerAt s).val 0, Cascade.pl 0 (readerAt s).property⟩
def trialAt (s x : Pos) := sig.f s (slotTag (sig.f s x))
theorem baseLaw (s x : Pos) :
    let d := sig.f s (sampleAt s)
    base (sig.f (Rising.T sig (trialAt s x) d) (sig.f s x))
      (sig.f (readerAt s) (slotTag (sig.f s x))) := by
  let d := sig.f s (sampleAt s)
  let y := trialAt s x
  let l := sig.f s x
  let r := sig.f (readerAt s) (slotTag (sig.f s x))
  have e := Weak.testx raw y.property d.property
  have g := Weak.app raw e l.property
  refine Weak.cat raw g ?_
  refine ⟨g.right,r.property,?_⟩
  simp only [sampleAt,readerAt,Fresh.tr,slotTag,Cascade.H,y,d,l,trialAt,
    Loose.sig,Cascade.a_eq,Cascade.h_eq,Fresh.me,Fresh.mi,Fresh.mz]
  exact Gate42.csrow _ _ (Fresh.mp x.property) (Fresh.mp s.property)

def Enhanced {V : Type} (m : Rising.Sig V) :=
  ∃ (H : V → V) (j g : V), (∀ x, m.f j (H x) = m.k x) ∧
    (∀ x y, m.f (H x) y = Rising.T m y x) ∧ m.f j j = j ∧
    (∀ c t x, m.f (m.f (m.f g c) t) x = m.f (m.f c (H x)) (m.f t x)) ∧
    ∀ s, ∃ u w, Single m.f H j s u w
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
  let H (x : w.cong.Space) := inj (slotTag (w.cong.rep x))
  have test (a b : Pos) : m.f (inj (slotTag a)) (inj b) = Rising.T m (inj b) (inj a) :=
    (w.cong.image (inc (a:=Rising.T sig b a) (b:=sig.f (slotTag a) b) (Weak.testx raw b.property a.property))).symm
  have action (x y) : m.f (H x) y = Rising.T m y x := by
    obtain ⟨b,rfl⟩ := w.cong.representative y
    exact (test (w.cong.rep x) b).trans (congrArg (Rising.T m (inj b)) (w.cong.repEq x))
  have point (a) : H (inj a) = inj (slotTag a) := by
    apply Rising.extensional (w.cong.pass w.laws)
    intro y
    obtain ⟨b,rfl⟩ := w.cong.representative y
    exact (action _ _).trans (test a b).symm
  have extract (x) : m.f j (H x) = m.k x := by
    obtain ⟨a,rfl⟩ := w.cong.representative x
    change m.f j (H (inj a)) = _
    rw [point]
    exact w.cong.image (inc (Weak.jh raw a.property))

  let g := inj ⟨1,by decide⟩
  have gen : ∀ c t x, m.f (m.f (m.f g c) t) x = m.f (m.f c (H x)) (m.f t x) := by
    intro c t x
    obtain ⟨a,rfl⟩ := w.cong.representative c
    obtain ⟨b,rfl⟩ := w.cong.representative t
    obtain ⟨d,rfl⟩ := w.cong.representative x
    change m.f (m.f (m.f g (inj a)) (inj b)) (inj d) =
      m.f (m.f (inj a) (H (inj d))) (m.f (inj b) (inj d))
    rw [point]
    exact w.cong.image (inc (Weak.unbound raw d.property a.property b.val))
  refine ⟨H,j,g,extract,action,w.cong.image (inc Gate42.jj),gen,?_⟩
  intro s
  obtain ⟨a,rfl⟩ := w.cong.representative s
  let W := inj (readerAt a)
  refine ⟨inj (sampleAt a),?_⟩
  refine Rising.oldReader m (w.cong.pass w.laws) (w.cong.split w.laws tot) H g action gen (inj a) (inj (sampleAt a)) W ?_
  intro x
  obtain ⟨b,rfl⟩ := w.cong.representative x
  let S := inj a
  let X := inj b
  have tr : inj (trialAt a b) = Fiber.test m.f H j S (m.f S X) := by
    change _ = m.f S (H (inj (sig.f a b)))
    rw [point]
    rfl
  have h := w.cong.image (inc (baseLaw a b))
  change m.f (Rising.T m (inj (trialAt a b)) (m.f S (inj (sampleAt a))))
    (m.f S X) = m.f W (inj (slotTag (sig.f a b))) at h
  change m.f (m.f (H (m.f S (inj (sampleAt a)))) (Fiber.test m.f H j S (m.f S X)))
    (m.f S X) = m.f W (H (m.f S X))
  rw [action,← tr]
  rw [← point] at h
  exact h

theorem model (no : ¬ Generated 2) : ∃ V : Type, Nonempty (System V) := by
  obtain ⟨w,z,H,j,g,extract,action,fix,gen,read⟩ := lower no
  let V := w.cong.Space
  let m := w.cong.model w.laws
  let e := w.cong.pass w.laws
  have diag (x y : V) : m.f (m.f (H x) x) y = y := by
    rw [action]
    exact e.diag _ _
  have sep : j ≠ g := by
    intro eq
    have id (x : V) : m.f j x = x := by
      have a := gen j j x
      rw [← eq,fix,fix,extract] at a
      exact a.trans (e.k _ _)
    have collapse (x y : V) : m.f x y = y := by
      have v := diag x y
      have hx := extract x
      rw [id] at hx
      rw [hx,show m.f (m.k x) x = x from e.k _ _] at v
      exact v
    apply w.cong.nontrivial w.laws w.sep
    apply Rising.extensional e
    intro t
    rw [collapse,collapse]
  refine ⟨V,⟨⟨m.f,H,j,g,fix,sep,?_,gen,diag,?_,read⟩⟩⟩
  · intro x y
    rw [extract]
    exact e.k _ _
  · intro b c
    refine ⟨m.h c b,?_⟩
    intro a
    rw [action,action]
    exact e.lens b c a
end Lower
end Fiber
#print axioms Fiber.model
