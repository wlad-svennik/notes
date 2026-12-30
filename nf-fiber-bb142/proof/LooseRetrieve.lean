import Loose
namespace Loose
open Cascade
local infixl:70 " ⋆ " => ap
local notation "A" => (1 : Nat)
variable {r : Nat → Nat → Prop} (v : Rules r)
local infix:50 " ≃ₙ " => Eqn r
include v
def j:=e0
def test := A ⋆ i
def C (x y) := A ⋆ K x ⋆ y
def u := A ⋆ C A j ⋆ K j
def S := C A u

omit v in
theorem pa : 0 < A := Nat.succ_pos _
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
theorem comp {x z} (p : 0<x) (q : 0<z) (y) :
    C x y ⋆ z ≃ₙ x ⋆ (y ⋆ z) :=
 cat v (unbound v q (pk x) y) (app v (kk v p (ph z)) (y ⋆ z))

theorem ux {x} (p : 0<x) : u ⋆ x ≃ₙ C x j := by
 have e := unbound v p (pc A j) (K j)
 have f := app v (comp v pa (ph x) j) (K j ⋆ x)
 have g := app v (arg v (jh v p) pa) (K j ⋆ x)
 have t := arg v (kk v pj p) (pl (K x) pa)
 exact cat v e (cat v f (cat v g t))

theorem Sx {c b x} (p : 0<c) (q : 0<x) :
    S ⋆ c ⋆ b ⋆ x ≃ₙ c ⋆ K x ⋆ (b ⋆ x) := by
 have a := app v (app v (comp v pa p u) b) x
 have h1 := app v (app v (arg v (ux v p) pa) b) x
 have h2 := unbound v q (pc c j) b
 have h3 := app v (comp v p (ph x) j) (b ⋆ x)
 have h4 := app v (arg v (jh v q) p) (b ⋆ x)
 exact cat v a (cat v h1 (cat v h2 (cat v h3 h4)))

theorem testx {x y} (p : 0<x) (q : 0<y) :
    test ⋆ K x ⋆ y ≃ₙ H y ⋆ x := by
 have a := unbound v q pi (K x)
 have b := app v (id v (ph y)) (K x ⋆ y)
 have c := arg v (kk v p q) (ph y)
 exact cat v a (cat v b c)


#print axioms Sx
#print axioms testx
end Loose
