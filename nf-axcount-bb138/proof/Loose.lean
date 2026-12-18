import Raw
namespace Loose
open Cascade
local infixl:70 " ⋆ " => ap
def edge (r : Nat → Nat → Prop) (x y) := r x y ∨ r y x
def gate (r : Nat → Nat → Prop) (x y u) :=
 edge r (T x y ⋆ (u ⋆ x)) (look x y ⋆ (u ⋆ y)) ∨
 edge r (T x y ⋆ (u ⋆ y)) (look x y ⋆ (u ⋆ x))
structure Rules (r : Nat → Nat → Prop) : Prop where
 k : ∀ x u, 0<x → 0<u → edge r (K x ⋆ u) x
 l : ∀ x y u, 0<x → 0<y → 0<u → gate r x y u
 g : ∀ x c b, 0<x → 0<c → edge r (c ⋆ H x ⋆ (b ⋆ x)) (0 ⋆ 1 ⋆ c ⋆ b ⋆ x)
 d : ∀ x y u, 0<x → 0<y → r y x → r x y → r (T x y ⋆ u) u
 f : ∀ x y u, 0<y → r x y → r y x → edge r (x ⋆ u) (y ⋆ u)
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
theorem app {x y} (f : x ≃ₙ y) (u) : x ⋆ u ≃ₙ y ⋆ u :=
 norm v (pl _ f.pos) (pl _ f.right) (v.f x y u f.right f.rel (rev v f).rel)
theorem kk {x y} (p : 0<x) (q : 0<y) : K x ⋆ y ≃ₙ x :=
 norm v (pl _ (pk x)) p (v.k x y p q)
theorem unbound {x c} (p : 0<x) (q : 0<c) (b) :
 0 ⋆ 1 ⋆ c ⋆ b ⋆ x ≃ₙ c ⋆ H x ⋆ (b ⋆ x) :=
 rev v (norm v (pr _ (pr b p)) (pr _ p) (v.g _ _ _ p q))
theorem testLaw {x y t} (e : x ≃ₙ y) (p : 0<t) : T y x ⋆ t ≃ₙ t :=
 ⟨pl _ (pl _ (ph y)),p,v.d _ _ _ e.right e.pos e.rel (rev v e).rel⟩
theorem gates {x y u} (p : 0<x) (q : 0<y) (t : 0<u) :
 (T x y ⋆ (u ⋆ x) ≃ₙ look x y ⋆ (u ⋆ y)) ∨
 (T x y ⋆ (u ⋆ y) ≃ₙ look x y ⋆ (u ⋆ x)) :=
 (v.l _ _ _ p q t).imp (norm v (pl _ (pl _ (ph x))) (pl _ (lookpos _ _)))
   (norm v (pl _ (pl _ (ph x))) (pl _ (lookpos _ _)))
theorem arg {x y f} (e : x ≃ₙ y) (p : 0<f) : f ⋆ x ≃ₙ f ⋆ y := by
 have dt := app v e (h x y)
 rcases gates v e.right e.pos p with g|g
 · exact cat v (rev v (testLaw v dt (pl x p))) (cat v (rev v g) (testLaw v e (pl y p)))
 · exact cat v (rev v (testLaw v e (pl x p))) (cat v g (testLaw v dt (pl y p)))
theorem reflGate {x y z} (p : 0<x) (q : 0<y) (t : 0<z) :
 T x y ⋆ z ≃ₙ look x y ⋆ z := by
 have a : 0<T x y := pl _ (ph x)
 rcases gates v p q (pk z) with g|g
 · exact cat v (rev v (arg v (kk v t p) a)) (cat v g (arg v (kk v t q) (lookpos _ _)))
 · exact cat v (rev v (arg v (kk v t q) a)) (cat v g (arg v (kk v t p) (lookpos _ _)))
theorem lens {x y u} (p : 0<x) (q : 0<y) (t : 0<u) :
 look x y ⋆ (u ⋆ y) ≃ₙ T x y ⋆ (u ⋆ x) := by
 rcases gates v p q t with g|g
 · exact rev v g
 · exact cat v (rev v (reflGate v p q (pl y t))) (cat v g (rev v (reflGate v p q (pl x t))))
theorem id {x} (p : 0<x) : i ⋆ x ≃ₙ x :=
 testLaw v (show (1:Nat) ≃ₙ 1 from ⟨by decide,by decide,refl v (by decide)⟩) p
theorem zerokey : r e0 0 := v.d i i 0 pi pi (refl v pi) (refl v pi)
theorem zfn {x} (p : 0<x) : 0 ⋆ x ≃ₙ e0 ⋆ x :=
 norm v (pr _ p) (pl _ pe) (v.f 0 e0 x pe (sym v pe (zerokey v)) (zerokey v))
theorem sep (n : ¬r 0 1) : ¬r e0 1 :=
 fun h => n (v.e e0 0 1 pe (Nat.succ_pos _) h (zerokey v))
#print axioms arg
#print axioms lens
#print axioms sep
end Loose
