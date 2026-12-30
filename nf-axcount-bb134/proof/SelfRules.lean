import LooseRaw

/-! Positive arguments suffice for action congruence. The lens can
choose a different positive witness for each context. -/
namespace SelfRules
open Cascade
open Loose (edge gate)
local infixl:70 " ⋆ " => ap
def variableGate (r : Nat → Nat → Prop) (x y u w : Nat) :=
 edge r (T x y ⋆ (u ⋆ x)) (T (x ⋆ w) (y ⋆ w) ⋆ (u ⋆ y)) ∨
 edge r (T x y ⋆ (u ⋆ y)) (T (x ⋆ w) (y ⋆ w) ⋆ (u ⋆ x))
structure Rules (r : Nat → Nat → Prop) : Prop where
 k : ∀ x u, 0<x → 0<u → edge r (K x ⋆ u) x
 l : ∀ x y u, 0<x → 0<y → 0<u → ∃ w, 0<w ∧ variableGate r x y u w
 g : ∀ x c b, 0<x → 0<c → edge r (c ⋆ x ⋆ H x ⋆ (b ⋆ x)) (1 ⋆ 0 ⋆ (c ⋆ x) ⋆ b ⋆ x)
 d : ∀ x y u, 0<x → 0<y → r y x → r x y → r (T x y ⋆ u) u
 f : ∀ x y u, 0<y → 0<u → r x y → r y x → edge r (x ⋆ u) (y ⋆ u)
 e : ∀ x y u, 0<x → 0<u → r x u → r x y → r y u

variable {r : Nat → Nat → Prop} (v : Rules r)
local infix:50 " ≃ₙ " => Eqn r
include v
theorem someRefl : ∃ t, 0<t ∧ r t t := by
 have q : 0<1 := Nat.succ_pos _
 have a := pl 1 (pk 1)
 rcases v.k 1 1 q q with h | h
 · exact ⟨1,q,v.e _ _ _ a q h h⟩
 · exact ⟨_,a,v.e _ _ _ q a h h⟩
theorem refl {x} (p : 0<x) : r x x := by
 obtain ⟨t,pt,h⟩ := someRefl v
 have g := v.d t t x pt pt h h
 exact v.e _ _ _ (pl _ (pl _ (ph _))) p g g
theorem sym {x y} (p : 0<x) (f : r x y) : r y x :=
 v.e x y x p p (refl v p) f
theorem rev {x y} (f : x ≃ₙ y) : y ≃ₙ x :=
 ⟨f.right,f.pos,sym v f.pos f.rel⟩
theorem cat {x y z} (f : x ≃ₙ y) (g : y ≃ₙ z) : x ≃ₙ z :=
 ⟨f.pos,g.right,v.e y x z f.right g.right g.rel (rev v f).rel⟩
theorem norm {x y} (p : 0<x) (q : 0<y) (e : edge r x y) : x ≃ₙ y :=
 ⟨p,q,e.elim (fun h=>h) (sym v q)⟩
theorem app {x y u} (f : x ≃ₙ y) (p : 0<u) : x ⋆ u ≃ₙ y ⋆ u :=
 norm v (pl _ f.pos) (pl _ f.right) (v.f x y u f.right p f.rel (rev v f).rel)
theorem kk {x y} (p : 0<x) (q : 0<y) : K x ⋆ y ≃ₙ x :=
 norm v (pl _ (pk x)) p (v.k x y p q)
theorem testLaw {x y t} (e : x ≃ₙ y) (p : 0<t) : T y x ⋆ t ≃ₙ t :=
 ⟨pl _ (pl _ (ph y)),p,v.d _ _ _ e.right e.pos e.rel (rev v e).rel⟩
theorem gates {x y u} (p : 0<x) (q : 0<y) (t : 0<u) :
 ∃ w, 0<w ∧ ((T x y ⋆ (u ⋆ x) ≃ₙ T (x ⋆ w) (y ⋆ w) ⋆ (u ⋆ y)) ∨
 (T x y ⋆ (u ⋆ y) ≃ₙ T (x ⋆ w) (y ⋆ w) ⋆ (u ⋆ x))) := by
 obtain ⟨w,pw,g⟩ := v.l _ _ _ p q t
 exact ⟨w,pw,g.imp (norm v (pl _ (pl _ (ph x))) (pl _ (pl _ (ph _))))
   (norm v (pl _ (pl _ (ph x))) (pl _ (pl _ (ph _))))⟩

theorem arg {x y f} (e : x ≃ₙ y) (p : 0<f) : f ⋆ x ≃ₙ f ⋆ y := by
 obtain ⟨w,pw,g⟩ := gates v e.right e.pos p
 have dt := app v e pw
 rcases g with g|g
 · exact cat v (rev v (testLaw v dt (pl x p))) (cat v (rev v g) (testLaw v e (pl y p)))
 · exact cat v (rev v (testLaw v e (pl x p))) (cat v g (testLaw v dt (pl y p)))
/-- Instantiate the expanded argument with K c.  For positive b, the
    previously established action and argument laws transport the instance
    along K c x = c.  No use of the generator law enters those laws. -/
theorem unbound {x c b} (p : 0<x) (q : 0<c) (s : 0<b) :
    1 ⋆ 0 ⋆ c ⋆ b ⋆ x ≃ₙ c ⋆ H x ⋆ (b ⋆ x) := by
  have h := kk v q p
  have a := app v (app v (arg v (rev v h) (show 0 < (1 ⋆ 0) by decide)) s) p
  have g := rev v (norm v (pr _ (pr b p)) (pr _ p) (v.g x (K c) b p (pk c)))
  have d := app v (app v h (ph x)) (pr b p)
  exact cat v a (cat v g d)
theorem id {x} (p : 0<x) : i ⋆ x ≃ₙ x :=
 testLaw v (show (1:Nat) ≃ₙ 1 from ⟨by decide,by decide,refl v (by decide)⟩) p
theorem zerokey : r e0 0 := v.d i i 0 pi pi (refl v pi) (refl v pi)
theorem zfn {x} (p : 0<x) : 0 ⋆ x ≃ₙ e0 ⋆ x :=
 norm v (pr _ p) (pl _ pe) (v.f 0 e0 x pe p (sym v pe (zerokey v)) (zerokey v))
theorem sep (n : ¬r 0 1) : ¬r e0 1 :=
 fun h => n (v.e e0 0 1 pe (Nat.succ_pos _) h (zerokey v))

end SelfRules
namespace SelfRules
open Cascade
local infixl:70 " ⋆ " => ap
local notation "A" => (ap 1 0)
variable {r : Nat → Nat → Prop} (v : Rules r)
local infix:50 " ≃ₙ " => Eqn r
include v
def j:=e0
def test := A ⋆ i
def C (x y) := A ⋆ K x ⋆ y
def u := A ⋆ C A j ⋆ K j
def S := C A u

omit v in
theorem pa : 0 < A := by decide
omit v in
theorem pc (x y) : 0 < C x y := pl _ (pl _ pa)
omit v in
theorem pj : 0 < j := pe
omit v in
theorem pt : 0 < test := pl _ pa
omit v in
theorem ps : 0 < S := pc _ _



theorem jh {x} (_p : 0<x) : j ⋆ H x ≃ₙ K x :=
 rev v (zfn v (ph _))
theorem comp {x z y} (p : 0<x) (q : 0<z) (t : 0<y) :
    C x y ⋆ z ≃ₙ x ⋆ (y ⋆ z) :=
 cat v (unbound v q (pk x) t) (app v (kk v p (ph z)) (pr y q))

theorem ux {x} (p : 0<x) : u ⋆ x ≃ₙ C x j := by
 have e := unbound v p (pc A j) (pk j)
 have f := app v (comp v pa (ph x) pj) (pr (K j) p)
 have g := app v (arg v (jh v p) pa) (pr (K j) p)
 have t := arg v (kk v pj p) (pl (K x) pa)
 exact cat v e (cat v f (cat v g t))

theorem Sx {c b x} (p : 0<c) (q : 0<x) (t : 0<b) :
    S ⋆ c ⋆ b ⋆ x ≃ₙ c ⋆ K x ⋆ (b ⋆ x) := by
 have a := app v (app v (comp v pa p (show 0<u from pl _ (pl _ pa))) t) q
 have h1 := app v (app v (arg v (ux v p) pa) t) q
 have h2 := unbound v q (pc c j) t
 have h3 := app v (comp v p (ph x) pj) (pr b q)
 have h4 := app v (arg v (jh v q) p) (pr b q)
 exact cat v a (cat v h1 (cat v h2 (cat v h3 h4)))

theorem testx {x y} (p : 0<x) (q : 0<y) :
    test ⋆ K x ⋆ y ≃ₙ H y ⋆ x := by
 have a := unbound v q pi (pk x)
 have b := app v (id v (ph y)) (pr (K x) q)
 have c := arg v (kk v p q) (ph y)
 exact cat v a (cat v b c)

open Loose (Pos liftRel)
def sig : Rising.Sig Pos where
 j := ⟨test,pt⟩
 b := ⟨S,ps⟩
 f x y := ⟨x.val ⋆ y.val,pl _ x.property⟩
 k x := ⟨K x.val,pk _⟩
 h x y := ⟨h y.val x.val,Nat.succ_pos _⟩

theorem cg : Rising.Cong sig (liftRel r) where
 refl x := ⟨x.property,x.property,refl v x.property⟩
 sym := fun _ _ h => rev v h
 tr := fun _ _ _ p q => cat v p q
 ap := fun _ y u _ p q => cat v (app v p u.property) (arg v q y.property)
theorem laws : Rising.Laws sig (liftRel r) where
 k x y := kk v x.property y.property
 b x u b := Sx v u.property x.property b.property
 diag x u := cat v (app v (testx v x.property x.property) u.property)
    (testLaw v (show x.val ≃ₙ x.val from ⟨x.property,x.property,refl v x.property⟩) u.property)
 lens x y u := by
   obtain ⟨w,pw,f⟩ := gates v y.property x.property u.property
   refine ⟨⟨w,pw⟩,?_⟩
   have g := testx v (pl w x.property) (pl w y.property)
   rcases f with f|f
   · exact Or.inl (cat v (app v g (pr u.val x.property))
      (cat v (rev v f) (rev v (app v (testx v x.property y.property) (pr u.val y.property)))))
   · exact Or.inr (cat v (app v g (pr u.val y.property))
      (cat v (rev v f) (rev v (app v (testx v x.property y.property) (pr u.val x.property)))))
theorem proper (no : ¬r 0 1) : Rising.Proper (liftRel r) :=
 fun h => sep v no (h ⟨e0,pe⟩ ⟨1,by decide⟩).rel
theorem projected (no : ¬r 0 1) (l : List (Pos × Pos)) :
 ∃ U, Rising.Cong sig U ∧ Rising.Laws sig U ∧
  ¬U (Rising.eye sig) (Rising.K sig (Rising.eye sig)) ∧
  ∀ a ∈ l, Rising.Split sig U a.1 a.2 := by
 obtain ⟨U,_,c,e,_,h,g⟩ := Rising.finite (cg v) (laws v) (proper v no) l
 exact ⟨U,c,e,h,g⟩

end SelfRules

namespace SelfRules
open Loose (Pos edge gate fork)
open CountUp (I)
open Fresh (constF tag tst tr me mi mz mo mp)
def variableFork (r : Nat → Nat → Prop) (x y u w : Nat) :=
 edge r (I (tst x y) (I u x)) (I (tst (I x w) (I y w)) (I u y)) ∨
 edge r (I (tst x y) (I u y)) (I (tst (I x w) (I y w)) (I u x))
structure Raw (r : Nat → Nat → Prop) : Prop where
 k : ∀ x u, 0<x → 0<u → edge r (I (constF x) u) x
 l : ∀ x y u, 0<x → 0<y → 0<u → ∃ w, 0<w ∧ variableFork r x y u w
 g : ∀ x c b, 0<x → 0<c → edge r (I (I (I c x) (tag x)) (I b x)) (I (I (I (I 1 0) (I c x)) b) x)
 d : ∀ x y u, 0<x → 0<y → r y x → r x y → r (I (tst x y) u) u
 f : ∀ x y u, 0<y → 0<u → r x y → r y x → edge r (I x u) (I y u)
 e : ∀ x y u, 0<x → 0<u → r x u → r x y → r y u

theorem fromRaw {r} (v : Raw r) : Rules (tr r) := by
 constructor
 · intro x u p q
   simp only [edge,tr,Cascade.K,Cascade.H,Cascade.h_eq,Cascade.a_eq,me,mi,mz]
   exact v.k _ _ (mp p) (mp q)
 · intro x y u p q t
   obtain ⟨w,pw,f⟩ := v.l _ _ _ (mp p) (mp q) (mp t)
   refine ⟨Fresh.mirror w,mp pw,?_⟩
   simp only [variableGate,edge,tr,Cascade.T,Cascade.H,Cascade.h_eq,Cascade.a_eq,me,mi,mz,Fresh.inv]
   exact f
 · intro x c b p q
   simp only [edge,tr,Cascade.H,Cascade.h_eq,Cascade.a_eq,me,mi,mz,mo]
   exact v.g _ _ _ (mp p) (mp q)
 · intro x y u p q f g
   simp only [tr,Cascade.T,Cascade.H,Cascade.h_eq,Cascade.a_eq,me,mi,mz]
   exact v.d _ _ _ (mp p) (mp q) f g
 · intro x y u p q f g
   simp only [edge,tr,Cascade.a_eq,mi]
   exact v.f _ _ _ (mp p) (mp q) f g
 · intro x y u p q f g
   exact v.e _ _ _ (mp p) (mp q) f g

theorem finite {r} (v : Raw r) (n : ¬r 0 1) (l : List (Pos × Pos)) :
 ∃ U, Rising.Cong sig U ∧ Rising.Laws sig U ∧
  ¬U (Rising.eye sig) (Rising.K sig (Rising.eye sig)) ∧
  ∀ a ∈ l, Rising.Split sig U a.1 a.2 := by
 apply projected (fromRaw v) _ l
 unfold tr
 rw [mz,mo]
 exact n


end SelfRules
