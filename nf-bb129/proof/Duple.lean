import Move
namespace Micro
variable {a : Code} {p q : Nat} {x y z : Loc}

theorem add_swap (m : Mem) (y z : Loc) (l n : Nat) :
     add (add m y l) z n = add (add m z n) y l := by
  by_cases he : y=z
  · subst y
    simp only [add,get_put,put_twice]
    rw [Nat.add_right_comm]
  · simp only [add,get_away _ _ he,get_away _ _ (Ne.symm he)]
    exact put_swap _ _ _ he

@[simp] theorem add_both (m : Mem) (x : Loc) (l n : Nat) :
    add (add m x l) x n = add m x (l+n) := by
  simp [add,Nat.add_assoc]

theorem afterput (m : Mem) (k l : Nat) (ne : x ≠ y) :
    add (put m x k) y l = put (add m y l) x k := by
  simp only [add,get_away _ _ ne]
  exact put_swap _ _ _ ne

theorem Dup.run (h : Dup a p x y z q) (ne : x ≠ y) (nf : x ≠ z) (m : Mem) :
    Steps a p m q (put (add (add m y (get m x)) z (get m x)) x 0) := by
 generalize he : get m x = n
 induction n generalizing m with
 | zero =>
   rw [add,add,Nat.add_zero,put_same,Nat.add_zero,put_same,← he,put_same]
   exact .no h.1 he
 | succ n ih =>
   let m' := add (add (put m x n) y 1) z 1
   have v : get m' x = n := by simp [m',add,Ne.symm ne,Ne.symm nf]
   have e : Steps a p m p m' :=
     .trans (.yes h.1 he) (.trans (.tick h.2.1) (.tick h.2.2))
   have u := ih m' v
   have d : put (add (add m' y n) z n) x 0 =
        put (add (add m y (n+1)) z (n+1)) x 0 := by
     simp only [m',afterput _ _ _ ne,afterput _ _ _ nf,put_twice]
     rw [add_swap _ z y 1 n,add_both,add_both,Nat.add_comm 1 n]
   exact e.trans (d ▸ u)
#print axioms Dup.run
end Micro
