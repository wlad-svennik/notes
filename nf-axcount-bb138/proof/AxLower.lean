import KCode
namespace AxCode
open Gate42 CountUp
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
section Lower
open Loose (Pos sig liftRel)

def base := liftRel (Fresh.tr Gate42.rel)
theorem raw : Weak.Rules (Fresh.tr Gate42.rel) := Weak.fromRaw Gate42.rows
def nameF : Pos := ⟨1, Nat.succ_pos _⟩
def twiceF (x : Pos) := sig.f nameF (sig.f nameF x)
theorem baseHit (x : Pos) : base (sig.f (sig.f nameF x) x) x := by
  refine ⟨(sig.f (sig.f nameF x) x).property,x.property,?_⟩
  simp only [Fresh.tr,nameF,Loose.sig,Cascade.a_eq,Fresh.mi,Fresh.mo]
  exact Gate42.hitrow _ (Fresh.mp x.property)
theorem baseRow (x y : Pos) : base (sig.f (twiceF x) y) (sig.f nameF x) := by
  refine ⟨(sig.f (twiceF x) y).property,(sig.f nameF x).property,?_⟩
  simp only [Fresh.tr,twiceF,nameF,Loose.sig,Cascade.a_eq,Fresh.mi,Fresh.mz,Fresh.mo]
  exact Gate42.steprow _ _ (Fresh.mp y.property)

/-- On the range of F, evaluation at p undoes F. The identity is omitted. -/
def Enhanced {V : Type} (m : Rising.Sig V) :=
  ∃ F p, (∀ x, m.f (m.f F (m.f F x)) p = m.f F x) ∧
      ∃ u, (∃ v, m.f F v = u) ∧ ∀ x, (∃ a, m.f F a = x) → m.f F x ≠ u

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
  let F := inj nameF
  have can (x y) : m.f (m.f F (m.f F x)) y = m.f F x := by
    obtain ⟨a,rfl⟩ := w.cong.representative x
    obtain ⟨b,rfl⟩ := w.cong.representative y
    exact w.cong.image (inc (baseRow a b))
  have hit (y) : m.f (m.f F y) y = y := by
    obtain ⟨b,rfl⟩ := w.cong.representative y
    exact w.cong.image (inc (baseHit b))
  let iden := Rising.eye m
  have idApp (x) : m.f iden x = x := (w.cong.pass w.laws).diag m.j x
  refine ⟨F,iden,fun x => can x iden,?_⟩
  by_cases idIn : ∃ a, m.f F a = iden
  · -- Every second image is constant and so misses the identity.
    refine ⟨iden,idIn,?_⟩
    rintro x ⟨v,rfl⟩ h
    have all (u : w.cong.Space) : u = m.f F v := by
      have q := can v u
      rw [h,idApp] at q
      exact q
    exact w.cong.nontrivial w.laws w.sep ((all _).trans (all _).symm)
  · -- If the identity is outside the image, its image has no predecessor there.
    refine ⟨m.f F iden,⟨iden,rfl⟩,?_⟩
    rintro x ⟨v,rfl⟩ h
    have q := can v iden
    rw [h,hit] at q
    exact idIn ⟨v,q.symm⟩
end Lower
#print axioms lower
end AxCode
