import Rising
import LooseRetrieve

namespace Loose
open Cascade
abbrev Pos := { n : Nat // 0<n }
local infixl:70 " ⋆ " => ap
def sig : Rising.Sig Pos where
 j := ⟨test,pt⟩
 b := ⟨S,ps⟩
 f x y := ⟨x.val ⋆ y.val,pl _ x.property⟩
 k x := ⟨K x.val,pk _⟩
 h x y := ⟨h y.val x.val,Nat.succ_pos _⟩
def liftRel (r : Nat → Nat → Prop) (x y : Pos) := Eqn r x.val y.val
variable {r : Nat → Nat → Prop} (v : Rules r)
local infix:50 " ≃ₙ " => Eqn r
include v
theorem cg : Rising.Cong sig (liftRel r) where
 refl x := ⟨x.property,x.property,refl v x.property⟩
 sym := fun _ _ h => rev v h
 tr := fun _ _ _ p q => cat v p q
 ap := fun _ y _ _ p q => cat v (app v p _) (arg v q y.property)
theorem laws : Rising.Laws sig (liftRel r) where
 k x y := kk v x.property y.property
 b x u _ := Sx v u.property x.property
 diag x u := cat v (app v (testx v x.property x.property) u.val)
    (testLaw v (show x.val ≃ₙ x.val from ⟨x.property,x.property,refl v x.property⟩) u.property)
 lens x y u := by
   refine ⟨sig.h y x,Or.inl ?_⟩
   have g := testx v (pl (h x.val y.val) x.property) (pl (h x.val y.val) y.property)
   exact cat v (app v g (u.val ⋆ x.val))
      (cat v (lens v y.property x.property u.property)
         (rev v (app v (testx v x.property y.property) (u.val ⋆ y.val))))
theorem proper (no : ¬r 0 1) : Rising.Proper (liftRel r) :=
 fun h => sep v no (h ⟨e0,pe⟩ ⟨1,by decide⟩).rel
theorem projected (no : ¬r 0 1) (l : List (Pos × Pos)) :
 ∃ U, Rising.Cong sig U ∧ Rising.Laws sig U ∧
  ¬U (Rising.eye sig) (Rising.K sig (Rising.eye sig)) ∧
  ∀ a ∈ l, Rising.Split sig U a.1 a.2 := by
 obtain ⟨U,_,c,e,_,h,g⟩ := Rising.finite (cg v) (laws v) (proper v no) l
 exact ⟨U,c,e,h,g⟩
#print axioms projected
end Loose
