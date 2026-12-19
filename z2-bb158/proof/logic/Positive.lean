import Gate42
namespace Positive158
open CountUp (I E)
open Gate42
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

abbrev L := an 0 (an 2 0)
abbrev K (c : Nat) := an c 0
abbrev Q (a : Nat) := pn 0 (a+1)
abbrev R (a : Nat) := pn 0 (E a 0)
abbrev W (a c : Nat) := pn 0 (I c a)
def Rel (x y : Nat) := Generated (I x y)
theorem posE (a b : Nat) : 0 < pn a b := Nat.succ_pos _
theorem posI {a} (b) (p : 0<a) : 0 < an a b := by unfold an; have := CountUp.le_right b a; omega
theorem posJ (a) {b} (p : 0<b) : 0 < an a b := by unfold an; have := CountUp.le_left b a; omega

theorem rows (a b c n) (p : 0<c) (h : n ∈ chunk a b c) : Generated n := by
  apply Generated.row a b c n p
  unfold kept
  split
  · exact h
  · exact List.mem_cons_of_mem _ h
theorem lawM (a b c) (p : 0<c) : Generated (rM a b c) := rows a b c _ p (List.mem_cons_self)
theorem lawD (a b c) (p : 0<c) : Generated (rD a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_self))
theorem lawG (a b c) (p : 0<c) : Generated (rG a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
theorem lawK (a b c) (p : 0<c) : Generated (rK a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
theorem lawB (a b c) (p : 0<c) : Generated (rB a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
theorem lawF (a b c) (p : 0<c) : Generated (rF a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
theorem lawH (a b c) (p : 0<c) : Generated (rH a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
theorem lawJ (a b c) (p : 0<c) : Generated (rJ a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
theorem lawL (a b c) (p : 0<c) : Generated (rL a b c) := rows a b c _ p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))
theorem lawP (a b c) (p : 0<c) (pa : 0<a) : Generated (rP a b c) :=
  .row a b c _ p (by rw [kept,ite_eq_right (Nat.ne_of_gt pa)]; exact List.mem_cons_self)

theorem cross {c a b} (p : 0<c) (h : Rel c a) (g : Rel c b) : Rel a b :=
  Generated.det (Generated.det (lawG a b c p) h) g

theorem refl {x} (p : 0<x) : Rel x x :=
  cross (posJ 0 (posE 2 (pn x 0))) (lawD 0 0 x p) (lawD 0 0 x p)
theorem sym {x y} (p : 0<x) (h : Rel x y) : Rel y x := cross p h (refl p)
theorem trans {x y z} (p : 0<x) (q : 0<y) (h : Rel x y) (g : Rel y z) : Rel x z :=
  cross q (sym p h) g
abbrev d (x y a : Nat) := an 0 (pn (pn x y) a)
theorem pass {x y} (p : 0<x) (h : Rel x y) (a) : Rel a (d x y a) :=
  Generated.det (lawH a y x p) h
theorem act {x y} (p : 0<x) (h : Rel x y) (f) (q : 0 < an f y) :
    Rel (an f x) (an f y) := by
  have a : Rel (d x y (an f x)) (d x y (an f y)) := lawB f y x p
  have b := trans (posJ f p) (posJ 0 (posE _ _)) (pass p h (an f x)) a
  exact trans (posJ f p) (posJ 0 (posE _ _)) b (sym q (pass p h (an f y)))
theorem prefixMap {c} (p : 0<c) (x) : Rel (an (K c) x) (pn c x) :=
  Generated.det (lawP c x c p p) (refl p)
theorem second {x y c} (p : 0<x) (q : 0<c) (h : Rel x y) :
    Rel (pn c x) (pn c y) := by
  have u := posI y (posI 0 q)
  exact trans (posE c x) u (cross (posI x (posI 0 q)) (prefixMap q x)
    (act p h (K c) u)) (prefixMap q y)
abbrev z := d 1 1 0
theorem zpos : 0 < z := posJ 0 (posE _ _)
theorem normalize {x} (p : 0<x) (h : Rel x 0) : Rel x z := by
  have one : 0 < 1 := by decide
  exact trans p (posJ 0 (posE _ _)) (pass one (refl one) x)
    (act (posE _ _) (second p (posE 1 1) h) 0 zpos)
theorem zero_unique {x y} (p : 0<x) (q : 0<y) (h : Rel x 0) (g : Rel y 0) : Rel x y :=
  cross zpos (sym p (normalize p h)) (sym q (normalize q g))
theorem separated (n : ¬ Generated 2) : ¬ Rel z 1 := by
  intro e
  have m := lawM 0 0 1 (by decide)
  have p := posJ 0 (posE (pn (an (Q 0) 1) (an 1 0)) (an 0 (pn 1 0)))
  exact n (show Rel 0 1 from cross p m (trans p zpos (normalize p m) e))
#print axioms act
#print axioms zero_unique
#print axioms separated
end Positive158
