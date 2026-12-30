import Local
namespace Unary
set_option maxHeartbeats 1000000

def rep : Nat → Bits → Bits
 | 0, r => r
 | n+1, r => i (rep n r)
theorem rep_snoc (n : Nat) (r : Bits) : rep n (i r) = i (rep n r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih,rep]
def block (v : Nat) (l : Bits) := rep (v+1) (z l)
def file : List Nat → Bits
 | [] => []
 | v::vs => block v (file vs)
def flipBlock (v : Nat) (r : Bits) := z (rep (v+1) r)
theorem same (a : Cell) : Go a a := go 0 rfl

def ScanL (q : Nat) := ∀ l r, step (rt q l (i r)) = lt q l (i r)
def ScanR (q : Nat) := ∀ l r, step (rt q l (i r)) = rt q (i l) r
theorem left {q : Nat} (sc : ScanL q) (n : Nat) (l r : Bits) :
    Go (lt q (rep n l) r) (lt q l (rep n r)) := by
  induction n generalizing r with
  | zero => exact same _
  | succ n ih =>
    rw [rep,lt_i,rep,← rep_snoc]
    exact (go 1 (sc _ _)).trans (ih _)

theorem right {q : Nat} (sc : ScanR q) (n : Nat) (l r : Bits) :
    Go (rt q l (rep n r)) (rt q (rep n l) r) := by
  induction n generalizing l with
  | zero => exact same _
  | succ n ih =>
    rw [rep,rep,← rep_snoc n l]
    exact (go 1 (sc _ _)).trans (ih _)

theorem carry (n : Nat) (l r : Bits) :
    Go (rt 5 (z l) (rep n r)) (rt 5 (z (rep n l)) r) := by
  induction n generalizing l with
  | zero => exact same _
  | succ n ih =>
    rw [rep,rep,← rep_snoc n l]
    exact (shift _ _).trans (ih _)

theorem carry_block (v : Nat) (l r : Bits) :
    Go (rt 5 (z l) (flipBlock v r)) (rt 5 (z (block v l)) r) := by
  unfold flipBlock block
  rw [rep,rep,← rep_snoc v (z l)]
  exact (shift_sep _ _).trans (carry v _ _)

theorem unchanged_block (v : Nat) (l r : Bits) :
    Go (rt 6 l (flipBlock v r)) (rt 6 (block v l) r) :=
  (zero_sep _ _).trans (right a6_1 (v+1) _ _)

theorem suffix (vs : List Nat) (r : Bits) :
    Go (lt 2 (file vs) (i r)) (rt 5 (z (i (z (file vs)))) r) := by
  induction vs generalizing r with
  | nil =>
    intro p
    exact bottom [] r p
  | cons v vs ih =>
    rw [file,block,rep,lt_i]
    refine (borrow _ _).trans ((left a47_1 v _ _).trans ?_)
    rw [lt_z]
    refine (fill _ _).trans ((ih _).trans ((carry v _ _).trans ?_))
    rw [rep_snoc]
    exact shift_sep _ _

theorem grow (v : Nat) (vs : List Nat) (r : Bits) :
    Go (lt 47 (file (v::vs)) r) (rt 5 (z (file ((v+1)::vs))) r) := by
  rw [file,block,file,block]
  refine (left a47_1 (v+1) _ _).trans ?_
  rw [lt_z]
  refine (fill _ _).trans ((suffix vs _).trans ?_)
  rw [show rep (v+1+1) (z (file vs)) = rep (v+1) (i (z (file vs))) from (rep_snoc _ _).symm]
  exact carry _ _ _

theorem shrink (v : Nat) (vs : List Nat) (r : Bits) :
    Go (lt 3 (file ((v+1)::vs)) r) (rt 5 (z (file (v::vs))) r) :=
  positive _ _
theorem test_zero (vs : List Nat) (r : Bits) :
    Go (lt 3 (file (0::vs)) r) (rt 6 (file (0::vs)) r) := zero_hit _ _

#print axioms grow
end Unary
