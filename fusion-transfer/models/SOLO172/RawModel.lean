import Gate42
namespace Cascade
open CountUp (pair_unpair unpair left_le right_le)
theorem smaller (n : Nat) (p : 0<n) : fst n<n ∧ snd n<n := by
 have e := pair_unpair (n/2)
 have a := left_le (unpair (n/2)).1 (unpair (n/2)).2
 have b := right_le (unpair (n/2)).1 (unpair (n/2)).2
 unfold fst snd
 omega
end Cascade

namespace Gate42
open CountUp (I E)
abbrev an (a b : Nat) := I b a
abbrev pn (a b : Nat) := E b a
end Gate42

namespace RawModel
open CountUp (I E)
open Gate42
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
abbrev Q (b : Nat) := pn 0 (Nat.succ b)
abbrev L (b : Nat) := pn 0 (I b 1)
abbrev T (c : Nat) := pn 0 (E 0 c)
abbrev K (b : Nat) := an (Nat.succ b) 0
abbrev R (s x : Nat) := an 0 (pn x s)
abbrev H (x : Nat) := R 1 x
abbrev d (u v t : Nat) := an 1 (pn (pn v u) t)
abbrev tag (b : Nat) := R b 1
def Rel (x y : Nat) := Generated (I x y)
theorem posE (a b : Nat) : 0 < pn a b := Nat.succ_pos _
theorem posI {a} (b) (p : 0<a) : 0 < an a b := by unfold an; have := CountUp.le_right b a; omega
theorem posJ (a) {b} (p : 0<b) : 0 < an a b := by unfold an; have := CountUp.le_left b a; omega
theorem posR (s x : Nat) : 0 < R s x := posJ _ (posE _ _)
theorem posD (x y t : Nat) : 0 < d x y t := posJ _ (posE _ _)
theorem onepos : 0 < (1 : Nat) := by decide

theorem rows (a b c n) (p : 0<c) (h : n ∈ chunk a b c) : Generated n := by
  apply Generated.row a b c _ p
  unfold kept
  split
  · exact h
  · exact List.mem_cons_of_mem _ h
theorem lawA (a b c) (p : 0<c) : Generated (rRow1 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawB (a b c) (p : 0<c) : Generated (rRow2 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawC (a b c) (p : 0<c) : Generated (rRow3 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawD (a b c) (p : 0<c) : Generated (rRow4 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawE (a b c) (p : 0<c) : Generated (rRow5 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawF (a b c) (p : 0<c) : Generated (rRow6 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawG (a b c) (p : 0<c) : Generated (rRow7 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawH (a b c) (p : 0<c) : Generated (rRow8 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawI (a b c) (p : 0<c) : Generated (rRow9 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawJ (a b c) (p : 0<c) : Generated (rRow10 a b c) :=
  rows a b c _ p (by simp [chunk])
theorem lawY (a b c) (p : 0<c) : Generated (rLast a b c) :=
  rows a b c _ p (by simp [chunk])

theorem lawP (a b c) (p : 0<c) (pa : 0<a) : Generated (rP a b c) :=
  .row a b c _ p (by rw [kept,ite_eq_right (Nat.ne_of_gt pa)]; exact List.mem_cons_self)
theorem joinR {x y t} (p : 0<y) (h : Rel y t) (g : Rel x t) : Rel x y :=
  Generated.det (Generated.det (lawE t x y p) h) g
theorem pass {x y} (p : 0<x) (h : Rel y x) (a) : Rel a (d y x a) :=
  Generated.det (lawG a y x p) h
theorem refl {x} (p : 0<x) : Rel x x := by
  have q := posJ 1 (posE (tag 1) (pn x 1))
  have r := joinR q (lawB 1 1 x p) (lawB 1 1 x p)
  exact joinR p (pass q r x) (pass q r x)
theorem sym {x y} (p : 0<x) (h : Rel x y) : Rel y x := by
  have k : Rel y y := by
    by_cases g : y=0
    · subst y; exact Generated.zero
    · exact refl (Nat.pos_of_ne_zero g)
  exact joinR p h k
theorem tr {x y z} (q : 0<y) (r : 0<z) (h : Rel x y) (g : Rel y z) : Rel x z :=
  joinR r (sym q g) h
theorem act {x y} (p : 0<x) (q : 0<y) (h : Rel x y) (f) :
    Rel (an f x) (an f y) := by
  have g : Rel (d y x (an f x)) (d x y (an f y)) := sym (posD _ _ _) (lawP x f y q p)
  have a := tr (posD _ _ _) (posD _ _ _) (pass p (sym p h) (an f x)) g
  exact joinR (posJ f q) (pass q h (an f y)) a
theorem prepend {c a} (p : 0<c) (h : Rel a c) (b) :
    Rel (an (K a) b) (pn c b) :=
  Generated.det (lawI b a c p) h
theorem both {a b x y} (pa : 0<a) (pb : 0<b) (px : 0<x) (py : 0<y)
    (h : Rel a b) (e : Rel x y) : Rel (pn a x) (pn b y) :=
  tr (posJ _ px) (posE _ _)
    (sym (posJ _ px) (prepend pa (refl pa) x))
    (tr (posJ _ py) (posE _ _) (act px py e (K a)) (prepend pb h y))
abbrev z := d 1 1 0
theorem zpos : 0 < z := posD _ _ _
theorem separated (n : ¬ Generated 2) : ¬ Rel z 1 := by
  intro e
  exact n (show Rel 0 1 from joinR onepos (sym zpos e) (pass onepos (refl onepos) 0))
#print axioms act
#print axioms both
#print axioms separated
end RawModel
