import Std
namespace CountUp
def pair (x y : Nat) := (x + y) * (x + y + 1) / 2 + y
def I (x y : Nat) := 2 * pair y x
def E (x y : Nat) := I x y + 1

theorem le_right (x y : Nat) : 2 * y ≤ I x y := by
  unfold I pair
  by_cases hz : y+x=0
  · omega
  have h := Nat.le_mul_of_pos_right (y+x) (show 0 < y+x by omega)
  rw [Nat.mul_add (y+x) (y+x) 1,Nat.mul_one]
  omega

theorem le_left (x y : Nat) : 2 * x ≤ I x y := by
  unfold I pair
  omega


def nxt : Nat × Nat → Nat × Nat
 | (0,y) => (y+1,0)
 | (x+1,y) => (x,y+1)
def unpair : Nat → Nat × Nat
 | 0 => (0,0)
 | n+1 => nxt (unpair n)

theorem right_le (x y) : y ≤ pair x y := by unfold pair; omega
theorem left_le (x y) : x ≤ pair x y := by
  by_cases w : x + y = 0
  · omega
  have h := Nat.le_mul_of_pos_right (x + y) (show 0 < x+y by omega)
  unfold pair
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem across (x y) : pair x (y+1) = pair (x+1) y + 1 := by
  unfold pair
  rw [show x + (y+1) = x+1+y by omega]
  omega

theorem wrap (y) : pair (y+1) 0 = pair 0 y + 1 := by
  simp only [pair,Nat.add_zero,Nat.zero_add]
  rw [Nat.add_mul, Nat.mul_add y (y+1), Nat.mul_one, Nat.one_mul]
  omega

theorem pair_unpair (n) : pair (unpair n).1 (unpair n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unpair]
    generalize unpair n = p at *
    rcases p with ⟨_|x,y⟩
    · exact (wrap y).trans (congrArg Nat.succ ih)
    · exact (across x y).trans (congrArg Nat.succ ih)

@[simp] theorem unpair_pair (x y) : unpair (pair x y) = (x,y) := by
  suffices ∀ n x y : Nat, x+y = n → unpair (pair x y) = (x,y) from this (x+y) x y rfl
  intro n
  induction n with
  | zero =>
    intro x y h
    obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
    rfl
  | succ n ih =>
    intro x y
    induction y generalizing x with
    | zero =>
      intro h
      rw [show x=n+1 by omega,wrap,unpair,ih 0 n (by omega)]
      rfl
    | succ y iy =>
      intro h
      rw [across,unpair,iy (x+1) (by omega)]
      rfl

theorem rest_le (n) : (unpair n).2 ≤ n := Nat.le_trans (right_le _ _) (Nat.le_of_eq (pair_unpair n))


inductive Letter where | a | b | c | z | s | i | f

structure F where
  t : Nat
  l : Nat
  p : Nat
  w : Nat

def F.push (r : F) (v : Nat) : F := ⟨v,pair r.t r.l,r.p,r.w⟩
def inst (c b : Nat) (r : F) : Letter → F
 | .a => r.push c
 | .b => r.push r.p
 | .c => r.push b
 | .z => r.push 0
 | .s => ⟨I (unpair r.l).1 r.t,(unpair r.l).2,r.p,r.w⟩
 | .i => ⟨r.t+1,r.l,r.p,r.w⟩
 | .f => ⟨r.t,r.l,r.p+(unpair r.w).1,(unpair r.w).2⟩

def stack : List Nat → Nat
 | [] => 0
 | x::l => pair x (stack l)

theorem pop_stack (l : List Nat) :
    unpair (stack l) = (l.headD 0, stack l.tail) := by
  cases l with
  | nil => rfl
  | cons x l => exact unpair_pair _ _


end CountUp
namespace Cascade
open CountUp (I E pair unpair unpair_pair)
def fst (n : Nat) := (unpair (n/2)).2
def snd (n : Nat) := (unpair (n/2)).1

theorem unI (x y) : fst (I x y)=x ∧ snd (I x y)=y ∧ I x y % 2=0 := by
 simp [fst,snd,I]
theorem unE (x y) : fst (E x y)=x ∧ snd (E x y)=y ∧ E x y % 2=1 := by
 simp [fst,snd,E,I,show (2*pair y x+1)/2=pair y x by omega]

end Cascade
namespace Loose
open CountUp (I E)
theorem termB (x y z : Nat) : x ≤ I y z → x ≤ E y z :=
 fun h => Nat.le_trans h (Nat.le_succ _)
theorem bigl (x y z) (p : x ≤ y) : x ≤ I y z := by have := CountUp.le_left y z;omega
theorem bigr (x y z) (p : x ≤ z) : x ≤ I y z := by have := CountUp.le_right y z;omega
theorem compare (a b c) (p : c ≤ a) : c ≠ E a b := by
 have h := CountUp.le_left a b
 unfold E
 omega

end Loose
