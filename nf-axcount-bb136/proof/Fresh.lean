import Cascade
namespace Fresh
open Cascade
local infixl:70 " ⋆ " => ap
structure Rules (r : Nat → Nat → Prop) : Prop where
 k : ∀ x u, 0<x → 0<u → r (K x ⋆ u) x
 l : ∀ x y u, 0<x → r (T x y ⋆ (u ⋆ x)) (look x y ⋆ (u ⋆ y))
 g : ∀ x c b, 0<x → r (c ⋆ H x ⋆ (b ⋆ x)) (0 ⋆ 1 ⋆ c ⋆ b ⋆ x)
 d : ∀ x y u, 0<x → r y x → r (T x y ⋆ u) u
 f : ∀ x y u, 0<y → r x y → r (x ⋆ u) (y ⋆ u)
 e : ∀ x y u, 0<u → r x u → r x y → r y u

variable {r : Nat → Nat → Prop} (v : Rules r)
local infix:50 " ≃ₙ " => Eqn r
include v
theorem refl {x} (p : 0<x) : r x x :=
 v.e _ x x p (v.k x 1 p (by decide)) (v.k x 1 p (by decide))
theorem sym {x y} (p : 0<x) (f : r x y) : r y x :=
 v.e x y x p (refl v p) f
theorem rev {x y} (f : x ≃ₙ y) : y ≃ₙ x :=
 ⟨f.right,f.pos,sym v f.pos f.rel⟩
theorem cat {x y z} (f : x ≃ₙ y) (g : y ≃ₙ z) : x ≃ₙ z :=
 ⟨f.pos,g.right,v.e y x z g.right g.rel (rev v f).rel⟩
theorem app {x y} (f : x ≃ₙ y) (u) : x ⋆ u ≃ₙ y ⋆ u :=
 ⟨pl _ f.pos,pl _ f.right,v.f x y u f.right f.rel⟩
theorem kk {x y} (p : 0<x) (q : 0<y) : K x ⋆ y ≃ₙ x :=
 ⟨pl _ (pk x),p,v.k x y p q⟩
theorem unbound {x c} (p : 0<x) (_q : 0<c) (b) :
 0 ⋆ 1 ⋆ c ⋆ b ⋆ x ≃ₙ c ⋆ H x ⋆ (b ⋆ x) :=
 rev v ⟨pr _ (pr b p),pr _ p,v.g _ _ _ p⟩
theorem testLaw {x y t} (e : x ≃ₙ y) (p : 0<t) : T y x ⋆ t ≃ₙ t :=
 ⟨pl _ (pl _ (ph y)),p,v.d _ _ _ e.right e.rel⟩
theorem lens {x y u} (p : 0<x) (_q : 0<y) (_t : 0<u) :
 look x y ⋆ (u ⋆ y) ≃ₙ T x y ⋆ (u ⋆ x) :=
 rev v ⟨pl _ (pl _ (ph x)),pl _ (lookpos _ _),v.l x y u p⟩
theorem arg {x y f} (e : x ≃ₙ y) (p : 0<f) : f ⋆ x ≃ₙ f ⋆ y :=
 cat v (rev v (testLaw v (app v e (h x y)) (pl x p)))
   (cat v (lens v e.right e.pos p) (testLaw v e (pl y p)))
theorem id {x} (p : 0<x) : i ⋆ x ≃ₙ x :=
 testLaw v (show (1:Nat) ≃ₙ 1 from ⟨by decide,by decide,refl v (by decide)⟩) p
theorem zerokey : r e0 0 := v.d i i 0 pi (refl v pi)
theorem zfn {x} (p : 0<x) : 0 ⋆ x ≃ₙ e0 ⋆ x :=
 ⟨pr _ p,pl _ pe,v.f 0 e0 x pe (sym v pe (zerokey v))⟩
theorem sep (n : ¬r 0 1) : ¬r e0 1 :=
 fun h => n (v.e e0 0 1 (Nat.succ_pos _) h (zerokey v))
#print axioms arg
#print axioms sep
end Fresh
