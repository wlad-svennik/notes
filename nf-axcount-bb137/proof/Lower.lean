import Rows
import Numerical

namespace NewCount
open Gate42
open Cascade (ap e0 i H K T pe pi ph pl pr Eqn)
open SelfRules (sig)
open Loose (Pos liftRel)
local infixl:70 " ⋆ " => ap
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
def r := Fresh.tr Gate42.rel
def base := liftRel r
theorem raw : SelfRules.Rules r := SelfRules.fromRaw Gate42.rows
def f : Pos := ⟨1, Nat.succ_pos _⟩
def j : Pos := ⟨e0, pe⟩
def h (x : Pos) : Pos := ⟨H x.val,ph _⟩
def gen := sig.f f j

theorem transport {b c} (bc : r b c) (p : 0<c) (a) : r (a ⋆ b) (a ⋆ c) := by
 unfold r Fresh.tr at *
 simp only [Cascade.a_eq, Fresh.mi]
 exact Gate42.arg bc (Fresh.mp p) _

theorem zero : r 0 e0 := SelfRules.sym raw pe (SelfRules.zerokey raw)
theorem jj : base (sig.f j j) j := by
 let x := 0 ⋆ e0
 have px : 0<x := pr _ pe
 have a : r 0 x := transport zero pe 0
 have b : Eqn r e0 (T i i ⋆ x) := ⟨pe,pl _ (pl _ (ph _)),transport a px (T i i)⟩
 have c := SelfRules.cat raw b (SelfRules.testLaw raw (show Eqn r i i from ⟨pi,pi,SelfRules.refl raw pi⟩) px)
 exact SelfRules.cat raw (SelfRules.rev raw (SelfRules.zfn raw pe)) (SelfRules.rev raw c)

theorem cancel (x : Pos) : base (sig.f (sig.f f (sig.f f x)) j) (sig.f f x) := by
 let b := f.val ⋆ x.val
 have pb : 0<b := pr _ x.property
 let a := f.val ⋆ b
 have pa : 0<a := pr _ pb
 have q : r (a ⋆ 0) b := by
   simp only [r,Fresh.tr,a,b,f,Cascade.a_eq,Fresh.mi,Fresh.mz,Fresh.mo]
   exact Gate42.get 1 (Fresh.mirror x.val) 1 (rU 1 (Fresh.mirror x.val) 1) (Nat.succ_pos _) (by simp [chunk])
 exact ⟨pl _ pa,pb,raw.e _ _ _ (pl _ pa) pb q (transport zero pe a)⟩

theorem orbit (a x : Pos) : base (sig.f (sig.f (sig.f gen j) a) x) x := by
 have b0 := SelfRules.unbound raw x.property pe a.val
 have g : Eqn r (1 ⋆ e0) (1 ⋆ 0) := SelfRules.rev raw ⟨Cascade.pl _ (by decide), Cascade.pl _ (by decide), transport zero pe 1⟩
 have b := SelfRules.cat raw (SelfRules.app raw (SelfRules.app raw (SelfRules.app raw g pe) a.property) x.property) b0
 have c := SelfRules.app raw (SelfRules.jh raw x.property) (pr a.val x.property)
 exact SelfRules.cat raw b (SelfRules.cat raw c (SelfRules.kk raw x.property (pr a.val x.property)))

theorem extract (x : Pos) : base (sig.f j (h x)) (sig.k x) :=
 SelfRules.jh raw x.property
theorem diag (x t : Pos) : base (sig.f (sig.f (h x) x) t) t :=
 SelfRules.testLaw raw (show Eqn r x.val x.val from ⟨x.property,x.property,SelfRules.refl raw x.property⟩) t.property

def pairAt (i : Nat) : Pos × Pos :=
  (⟨(CountUp.unpair i).1+1,Nat.succ_pos _⟩,⟨(CountUp.unpair i).2+1,Nat.succ_pos _⟩)
theorem covers (a b : Pos) : ∃ i, pairAt i = (a,b) := by
  rcases a with ⟨a,h⟩
  rcases b with ⟨b,k⟩
  refine ⟨CountUp.pair (a-1) (b-1),?_⟩
  apply Prod.ext <;> apply Subtype.ext <;> simp only [pairAt,CountUp.unpair_pair] <;> omega

def Enhanced {V : Type} (m : RevRising.Sig V) :=
  ∃ F p, (∀ x, m.f (m.f F (m.f F x)) p = m.f F x) ∧
      ∃ u, (∃ v, m.f F v = u) ∧ ∀ x, (∃ a, m.f F a = x) → m.f F x ≠ u

theorem lower (no : ¬Generated 2) :
    ∃ w : RevRising145.Stage sig, (∀ a b, RevRising.Split sig w.rel a b) ∧
      Enhanced (w.cong.model w.laws) := by
  have n : ¬r 0 1 := by
    unfold r Fresh.tr
    rw [Fresh.mz,Fresh.mo]
    exact no
  let c := SelfRules.cg raw
  let e := SelfRules.laws raw
  let init : RevRising145.Stage sig := ⟨base,c,e,RevRising.distinct c e (SelfRules.proper raw n)⟩
  obtain ⟨w,inc,tot⟩ := init.saturate pairAt covers
  refine ⟨w,tot,?_⟩
  let m := w.cong.model w.laws
  let inj := w.cong.inj
  let F := inj f
  let J := inj j
  let eye := RevRising.eye m
  let ke := m.k eye
  have pass := w.cong.pass w.laws
  have idApp (x) : m.f eye x = x := pass.diag m.j x
  have can (x) : m.f (m.f F (m.f F x)) J = m.f F x := by
    obtain ⟨a,rfl⟩ := w.cong.representative x
    exact w.cong.image (inc (cancel a))
  have start : m.f (m.f F J) J = ke := by
    apply RevRising.extensional pass
    intro a
    rw [show m.f ke a = eye from pass.k _ _]
    apply RevRising.extensional pass
    intro x
    rw [idApp]
    obtain ⟨a,rfl⟩ := w.cong.representative a
    obtain ⟨x,rfl⟩ := w.cong.representative x
    exact w.cong.image (inc (orbit a x))
  have diff : eye ≠ J := by
    intro eq
    apply w.cong.nontrivial w.laws w.sep
    change eye = ke
    obtain ⟨x,hx⟩ := w.cong.representative ke
    rw [← hx]
    have tag : inj (h x) = m.k (inj x) := by
      have ex : m.f J (inj (h x)) = m.k (inj x) := w.cong.image (inc (extract x))
      rwa [← eq,idApp] at ex
    apply RevRising.extensional pass
    intro t
    obtain ⟨t,rfl⟩ := w.cong.representative t
    have a : m.f (m.f (inj (h x)) (inj x)) (inj t) = inj t := w.cong.image (inc (diag x t))
    rw [tag,show m.f (m.k (inj x)) (inj x) = inj x from pass.k _ _] at a
    exact (idApp _).trans a.symm
  exact ⟨F,J,can,SelfApplication.gap (m.f F) (fun u => m.f u J) J ke eye J
    can start (pass.k _ _) (idApp J) (w.cong.image (inc jj)) diff⟩

theorem nohalt_quotient (h : ¬NFCS.Binary.Halts NFCS.Binary.compact ⟨0,0,0⟩) :
    ∃ w : RevRising145.Stage sig, (∀ a b, RevRising.Split sig w.rel a b) ∧
      Enhanced (w.cong.model w.laws) :=
  lower (fun d => h (CountingMachine.table_checked.2.2.2.2.mpr d))

#print axioms nohalt_quotient
end NewCount
