import RevRising
namespace RevRising
namespace Cong
variable {A : Type} {s : Sig A} {R : A → A → Prop}
variable (c : Cong s R) (e : Laws s R)
def setoid : Setoid A :=
  ⟨R, ⟨c.refl,fun p => c.sym p,fun p q => c.tr p q⟩⟩
abbrev Space := Quotient c.setoid
def inj (x : A) : c.Space := Quotient.mk c.setoid x
theorem representative (x : c.Space) : ∃ y, c.inj y = x :=
 Quotient.inductionOn x (fun y => ⟨y,rfl⟩)
noncomputable def rep (x : c.Space) := Classical.choose (c.representative x)
theorem repEq (x : c.Space) : c.inj (c.rep x) = x :=
 Classical.choose_spec (c.representative x)
theorem image {x y : A} (h : R x y) : c.inj x = c.inj y :=
 Quotient.sound (s:=c.setoid) h
include e in
theorem imageK (x y : A) (h : R x y) : c.inj (s.k x) = c.inj (s.k y) :=
 c.image (kcon c e h)
noncomputable def model := (⟨c.inj s.j,
 Quotient.lift (s:=c.setoid) (fun x => c.inj (s.k x)) (c.imageK e),
 c.inj s.b,
 Quotient.lift₂ (s₁:=c.setoid) (s₂:=c.setoid) (fun a b => c.inj (s.f a b))
   (fun _ _ _ _ p q => c.image (c.ap p q)),
 fun x y => c.inj (s.h (c.rep x) (c.rep y))⟩ : Sig c.Space)
theorem pass : Laws (c.model e) Eq where
 k x y := Quotient.inductionOn₂ x y (fun a b => c.image (e.k a b))
 b x u v := Quotient.inductionOn₃ x u v (fun a b d => c.image (e.b a b d))
 diag x y := Quotient.inductionOn₂ x y (fun a b => c.image (e.diag a b))
 lens x y u := by
   let t := c.model e
   obtain ⟨w,h⟩ := e.lens (c.rep x) (c.rep y) (c.rep u)
   refine ⟨c.inj w,?_⟩
   have g : t.f (T t (t.f (c.inj (c.rep y)) (c.inj w)) (t.f (c.inj (c.rep x)) (c.inj w)))
       (t.f (c.inj (c.rep u)) (c.inj (c.rep x))) =
       t.f (T t (c.inj (c.rep x)) (c.inj (c.rep y))) (t.f (c.inj (c.rep u)) (c.inj (c.rep y))) ∨
       t.f (T t (t.f (c.inj (c.rep y)) (c.inj w)) (t.f (c.inj (c.rep x)) (c.inj w)))
       (t.f (c.inj (c.rep u)) (c.inj (c.rep y))) =
       t.f (T t (c.inj (c.rep x)) (c.inj (c.rep y))) (t.f (c.inj (c.rep u)) (c.inj (c.rep x))) :=
     h.imp (fun f => c.image f) (fun f => c.image f)
   rw [c.repEq,c.repEq,c.repEq] at g
   exact g
theorem split (z : ∀ a b, Split s R a b) : Total (c.model e) := by
 intro x y
 refine Quotient.inductionOn₂ x y ?_
 intro a b
 rcases z a b with h|h
 · exact Or.inl (c.image h)
 · right
   intro u v
   exact Quotient.inductionOn₂ u v (fun m n => c.image (h m n))
theorem nontrivial (h : ¬R (eye s) (K s (eye s))) :
 eye (c.model e) ≠ K (c.model e) (eye (c.model e)) := by
 intro g
 exact h (Quotient.exact (s:=c.setoid) (a:=eye s) (b:=K s (eye s)) g)

theorem calibrated (h : ¬R (eye s) (K s (eye s))) (z : ∀ a b, Split s R a b) :
 let t := c.model e
 let a := eye t
 let b := K t a
 let w := W t a b
 (∀ x y, x ≠ y → t.f (t.f w (K t x)) y = T t a a) ∧
 (∀ x, t.f (t.f w (K t x)) x ≠ T t a a) :=
 weak (c.pass e) (c.split e z) _ _ (c.nontrivial e h)
#print axioms calibrated
end Cong
end RevRising
