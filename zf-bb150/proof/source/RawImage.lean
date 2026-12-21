import Gate42
namespace RawImage
open CountUp (I E)
open Gate42
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

abbrev K (c : Nat) := pn 0 c
abbrev Q (a : Nat) := pn 0 a
abbrev H (c : Nat) := an c 0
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
theorem lawB (a b c) (p : 0<c) : Generated (rLast a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawG (a b c) (p : 0<c) : Generated (rRow2 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawF (a b c) (p : 0<c) : Generated (rRow3 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawK (a b c) (p : 0<c) : Generated (rRow4 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawH (a b c) (p : 0<c) : Generated (rRow5 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawM (a b c) (p : 0<c) : Generated (rRow6 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawD (a b c) (p : 0<c) : Generated (rRow7 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawFusion (a b c) (p : 0<c) : Generated (rRow1 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawP (a b c) (p : 0<c) (pa : 0<a) : Generated (rP a b c) :=
  .row a b c _ p (by rw [kept,ite_eq_right (Nat.ne_of_gt pa)]; exact List.mem_cons_self)

/-- G eliminates a common right endpoint. Only the new right endpoint
    has a positivity guard. The distinction matters for raw zero. -/
theorem joinR {x y t} (p : 0<y) (h : Rel y t) (g : Rel x t) : Rel x y :=
  Generated.det (Generated.det (lawG t x y p) h) g
abbrev d (x y a : Nat) := an 0 (pn (pn x a) y)
theorem pass {x y} (p : 0<x) (h : Rel y x) (a) : Rel a (d x y a) :=
  Generated.det (lawH a y x p) h
/-- Start with the positive projection name from D. Apply G to its
    projection twice, then use H to give x a common endpoint with itself. -/
theorem refl {x} (p : 0<x) : Rel x x := by
  have q := posJ 1 (posE x 0)
  have r := joinR q (lawD 0 0 x p) (lawD 0 0 x p)
  exact joinR p (pass q r x) (pass q r x)
theorem sym {x y} (p : 0<x) (h : Rel x y) : Rel y x := by
  have k : Rel y y := by
    by_cases g : y=0
    · subst y; exact Generated.zero
    · exact refl (Nat.pos_of_ne_zero g)
  exact joinR p h k
theorem trans {x y z} (q : 0<y) (r : 0<z) (h : Rel x y) (g : Rel y z) : Rel x z :=
  joinR r (sym q g) h
theorem act {x y} (p : 0<x) (h : Rel y x) (f) :
    Rel (an f y) (an f x) := by
  have e : Rel (d x y (an f x)) (d x y (an f y)) := sym (posJ 0 (posE _ _)) (lawB f y x p)
  have a := trans (posJ 0 (posE _ _)) (posJ 0 (posE _ _)) (pass p h (an f x)) e
  exact joinR (posJ f p) a (pass p h (an f y))
theorem prefixMap {c} (p : 0<c) (x) : Rel (an (K c) x) (pn c x) :=
  Generated.det (lawP c x c p p) (refl p)
theorem second {x y c} (p : 0<y) (q : 0<c) (h : Rel x y) :
    Rel (pn c x) (pn c y) := by
  have u := posI y (show 0 < K c from posE _ _)
  have t := posI x (show 0 < K c from posE _ _)
  exact trans u (posE c y)
    (trans t u (sym t (prefixMap q x)) (act p h (K c))) (prefixMap q y)
/-- H gives the edge from raw zero to this positive representative.
    The reverse edge would have an unguarded target and is never needed. -/
abbrev z := d 1 1 0
theorem zpos : 0 < z := posJ 0 (posE _ _)
theorem first {c b} (p : 0<c) (q : 0<b) (e : Rel c b) (x) : Rel (pn c x) (pn b x) := by
  have f : Rel (an (K c) x) (pn b x) := Generated.det (lawP c x b q p) (sym p e)
  have k := posI x (show 0 < K c from posE _ _)
  exact trans k (posE _ _) (sym k (prefixMap p x)) f
theorem normalize {x} (p : 0<x) (h : Rel 0 x) : Rel x z := by
  have one : 0 < 1 := by decide
  have k : Rel z (d 1 1 x) := act (posE _ _) (first (posE _ _) (posE _ _) (second p one h) 1) 0
  exact joinR zpos k (pass one (refl one) x)
theorem zero_unique {x y} (p : 0<x) (q : 0<y) (h : Rel 0 x) (g : Rel 0 y) : Rel x y :=
  joinR q (normalize q g) (normalize p h)
theorem separated (n : ¬ Generated 2) : ¬ Rel z 1 := by
  intro e
  have one : 0 < 1 := by decide
  exact n (show Rel 0 1 from joinR one (sym zpos e) (pass one (refl one) 0))
#print axioms act
#print axioms zero_unique
#print axioms separated
end RawImage
