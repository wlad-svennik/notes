import Micro
namespace Micro
open Loc
variable {a : Code} {p q : Nat} {x y z : Loc}

theorem Mov.run (h : Mov a p x y q) (ne : x ≠ y) (m : Mem) :
    Steps a p m q (put (add m y (get m x)) x 0) := by
 generalize he : get m x = n
 induction n generalizing m with
 | zero =>
   rw [add,Nat.add_zero,put_same,← he,put_same]
   exact .no h.1 he
 | succ n ih =>
   let m' := put (put m x n) y (get (put m x n) y+1)
   have v : get m' x = n := by simp [m',Ne.symm ne]
   have e : Steps a p m p m' := .trans (.yes h.1 he) (.tick h.2)
   have u := ih m' v
   have d : put (add m' y n) x 0 = put (add m y (n+1)) x 0 := by
     simp only [m',add,get_away _ _ ne,get_put,put_twice]
     rw [put_swap m n _ ne,put_twice]
     congr 2
     omega
   exact e.trans (d ▸ u)
#print axioms Mov.run
end Micro
