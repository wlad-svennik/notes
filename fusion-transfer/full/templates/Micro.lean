import Symbols

namespace Micro

inductive Loc where
 | B | C | L | S | W | R | O | T
 deriving DecidableEq, Repr

open Loc
structure Mem where
 b : Nat
 c : Nat
 l : Nat
 s : Nat
 w : Nat
 r : Nat
 o : Nat
 t : Nat
 deriving DecidableEq, Repr

def get (m : Mem) : Loc → Nat
 | B => m.b
 | C => m.c
 | L => m.l
 | S => m.s
 | W => m.w
 | R => m.r
 | O => m.o
 | T => m.t

def put (m : Mem) (j : Loc) (v : Nat) : Mem :=
 match j with
 | B => {m with b:=v}
 | C => {m with c:=v}
 | L => {m with l:=v}
 | S => {m with s:=v}
 | W => {m with w:=v}
 | R => {m with r:=v}
 | O => {m with o:=v}
 | T => {m with t:=v}

def add (m : Mem) (j : Loc) (n : Nat) := put m j (get m j + n)

inductive Op where
 | up (j : Loc) (y : Nat)
 | dn (j : Loc) (y n : Nat)
 | halt
 deriving DecidableEq, Repr

abbrev Code := Nat → Op

inductive Steps (a : Code) : Nat → Mem → Nat → Mem → Prop
 | tick {p j q m} (h : a p = .up j q) : Steps a p m q (put m j (get m j+1))
 | yes {p j q z m k} (h : a p = .dn j q z) (v : get m j=k+1) : Steps a p m q (put m j k)
 | no {p j q z m} (h : a p = .dn j q z) (v : get m j=0) : Steps a p m z m
 | trans {p m q f u e} (h : Steps a p m q f) (g : Steps a q f u e) : Steps a p m u e

def Mov (a : Code) (p : Nat) (x y : Loc) (q : Nat) : Prop :=
 a p = .dn x (p+1) q ∧ a (p+1) = .up y p
def Dup (a : Code) (p : Nat) (x y z : Loc) (q : Nat) : Prop :=
 a p = .dn x (p+1) q ∧ a (p+1) = .up y (p+2) ∧ a (p+2) = .up z p
def Unpair (a : Code) (p : Nat) (x : Loc) (q : Nat) : Prop :=
 a p = .dn x (p+1) (p+6) ∧ a (p+1) = .dn L (p+2) (p+3) ∧ a (p+2) = .up O p ∧
 Mov a (p+3) O L (p+5) ∧ a (p+5) = .up L p ∧ Mov a (p+6) O x q
def Pair (a : Code) (p q : Nat) : Prop :=
 a p = .up T (p+1) ∧ a (p+1) = .dn L (p+2) (p+3) ∧ a (p+2) = .up O p ∧
 Mov a (p+3) T L (p+5) ∧ a (p+5) = .dn L (p+1) q

@[simp] theorem get_put (m : Mem) (x : Loc) (k : Nat) :
    get (put m x k) x = k := by cases x <;> rfl
@[simp] theorem get_away (m : Mem) {x y : Loc} (k : Nat) (h : x ≠ y) :
    get (put m x k) y = get m y := by cases x <;> cases y <;> first | rfl | contradiction
@[simp] theorem put_same (m : Mem) (x : Loc) : put m x (get m x) = m := by cases x <;> rfl
@[simp] theorem put_twice (m : Mem) (x : Loc) (k l : Nat) :
    put (put m x k) x l = put m x l := by cases x <;> rfl
theorem put_swap (m : Mem) {x y : Loc} (k l : Nat) (h : x ≠ y) :
    put (put m x k) y l = put (put m y l) x k := by
  cases x <;> cases y <;> first | rfl | contradiction

end Micro
