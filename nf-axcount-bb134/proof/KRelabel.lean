import CascadeSelector
import C188RelabelBasis

/-!
Relabel the codes of functions by an involution.  Application changes in
its first argument only.  Each curried stage of the tester therefore needs
another occurrence of the involution.  The selector can be conjugated once,
because its test for a unique hit uses the unchanged identity.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace KRelabel
variable {V : Type} (a : Cascade.Algebra V)
local infixl:70 " ⋆ " => a.f

def basis : NF188.Relabel.Basis V :=
  ⟨a.f,a.k,a.b,a.ka,a.ba,fun {_ _} => a.ext _ _⟩

def changeTest (p : V) :=
  p ⋆ a.comp p (a.comp (a.b ⋆ a.k p) (a.comp a.q p))

def changeChoose (p j : V) := p ⋆ a.comp p (a.comp j p)

variable (p : V) (ip : ∀ x, a.f p (a.f p x) = x)

include ip in
theorem changeTest_law (x y u : V) :
    (p ⋆ ((p ⋆ ((p ⋆ changeTest a p) ⋆ (p ⋆ a.k x))) ⋆ y)) ⋆ u =
      a.q ⋆ a.k x ⋆ y ⋆ u := by
  simp only [changeTest,ip,a.compose,a.ba,a.ka]

def algebra (fix : p ⋆ a.e = a.e) : Cascade.Algebra V where
  f h x := p ⋆ h ⋆ x
  k x := p ⋆ a.k x
  b := ((basis a).relabel p ip).B
  q := changeTest a p
  e := a.e
  n := a.n
  nontrivial := a.nontrivial
  ext _ _ := ((basis a).relabel p ip).ext
  ka := ((basis a).relabel p ip).k_app
  ba := ((basis a).relabel p ip).b_app
  identity x := by rw [show p ⋆ a.e = a.e from fix, a.identity]
  diag x u := (changeTest_law a p ip x x u).trans (a.diag x u)
  off x y ne u := (changeTest_law a p ip x y u).trans (a.off x y ne u)

variable (fix : a.f p a.e = a.e)
theorem select (j : V) (sj : a.Select j) :
    (algebra a p ip fix).Select (changeChoose a p j) := by
  intro h
  have expr : (algebra a p ip fix).f (changeChoose a p j) h =
      p ⋆ (j ⋆ (p ⋆ h)) := by
    change p ⋆ changeChoose a p j ⋆ h = _
    rw [changeChoose,ip,a.compose,a.compose]
  rw [expr]
  rcases sj (p ⋆ h) with ⟨x,hx,hk⟩ | ⟨h0,hn⟩
  · refine Or.inl ⟨x,hx,fun y => ?_⟩
    change p ⋆ (p ⋆ (j ⋆ (p ⋆ h))) ⋆ y = x
    rw [ip,hk]
  · exact Or.inr ⟨h0,by rw [hn,ip]⟩

include ip fix in
theorem count (j : V) (sj : a.Select j) (f : V)
    (advance : ∀ x, f ⋆ (f ⋆ x)=p ⋆ a.k (f ⋆ x))
    (zero : ∀ x, p ⋆ x ≠ a.e → (∀ u, p ⋆ x ≠ a.k u) → f ⋆ x = a.e) :
    ∃ (b : Cascade.Algebra V) (J F : V), b.Select J ∧
      (∀ x y, b.f (b.f F (b.f F x)) y = b.f F x) ∧
      (∀ y, b.f (b.f F J) y = y) := by
  let b := algebra a p ip fix
  let J := changeChoose a p j
  let F := p ⋆ f
  have sel : b.Select J := select a p ip fix j sj
  have act (x : V) : b.f F x = f ⋆ x := by
    change p ⋆ (p ⋆ f) ⋆ x = _
    rw [ip]
  have ne : p ⋆ J ≠ a.e := by
    intro h
    apply Cascade.Algebra.never sel b.e
    change p ⋆ J ⋆ a.e = a.e
    rw [h,a.identity]
  have nc (u : V) : p ⋆ J ≠ a.k u := by
    intro h
    have all (x : V) : b.k x = u := by
      rw [← Cascade.Algebra.extract sel]
      change p ⋆ J ⋆ (b.row x) = u
      rw [h,a.ka]
    obtain ⟨x,y,xy⟩ := b.nontrivial
    apply xy
    calc
      x = b.f (b.k x) x := (b.ka _ _).symm
      _ = b.f (b.k y) x := by rw [all,all]
      _ = y := b.ka _ _
  refine ⟨b,J,F,sel,?_,?_⟩
  · intro x y
    rw [act,act,advance]
    exact b.ka _ _
  · intro y
    rw [act,zero J ne nc]
    exact b.identity _
#print axioms count
end KRelabel
