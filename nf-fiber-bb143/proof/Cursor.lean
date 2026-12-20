import Correct
namespace CountUp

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

def fields : List Nat → Nat → Nat
 | [], r => r
 | d::ds, r => pair d (fields ds r)

def takeFields : Nat → Nat → List Nat × Nat
 | 0,r => ([],r)
 | k+1,r =>
   let p := unpair r
   let t := takeFields k p.2
   (p.1 :: t.1,t.2)

@[simp] theorem take_fields (ds r) : takeFields ds.length (fields ds r) = (ds,r) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [takeFields,fields,ih]

theorem take_le (k r) : (takeFields k r).2 ≤ r := by
  induction k generalizing r with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (ih _) (rest_le r)

def put : Cmd → Nat → Nat
 | .man d,r => pair 0 (pair d r)
 | .mode d,r => pair 1 (pair d r)
 | .ax d ds e,r => pair (ds.length+2) (pair d (fields ds (pair e r)))

def fetch (n : Nat) : Cmd × Nat :=
 let a := unpair n
 let b := unpair a.2
 match a.1 with
 | 0 => (.man b.1,b.2)
 | 1 => (.mode b.1,b.2)
 | k+2 =>
   let t := takeFields k b.2
   let z := unpair t.2
   (.ax b.1 t.1 z.1,z.2)

@[simp] theorem fetch_put (c r) : fetch (put c r) = (c,r) := by
  cases c <;> simp [put,fetch]

theorem fetch_le (n) : (fetch n).2 ≤ n := by
  have b := Nat.le_trans (rest_le (unpair n).2) (rest_le n)
  simp only [fetch]
  split
  · exact b
  · exact b
  · exact Nat.le_trans (rest_le _) (Nat.le_trans (take_le _ _) b)

def trailing : Nat → Word
 | 0 => []
 | k+1 => (fetch k).1 :: trailing (fetch k).2
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (fetch_le _)

def encode : Word → Nat
 | [] => 0
 | c::w => put c (encode w) + 1

@[simp] theorem decode (w : Word) : trailing (encode w) = w := by
  induction w with
  | nil => rw [encode,trailing]
  | cons c w ih => rw [encode,trailing,fetch_put]; exact congrArg (List.cons c) ih

-- Refill with epoch n, no initial cursor. The first command has tag zero.
def epoch (n : Nat) : Word :=
  (fetch (pair 0 n)).1 :: trailing (fetch (pair 0 n)).2

theorem epoch_embed (k : Nat) (w : Word) : epoch (pair k (encode w)) = .man k :: w := by
  simp [epoch,fetch]

theorem covers (start : Nat) (h : Proof 3) : ∃ n ≥ start, ∀ m, Hit m (epoch n) := by
  obtain ⟨w,hw⟩ := detects.mp h
  refine ⟨pair start (encode w),left_le _ _,?_⟩
  intro m
  obtain ⟨v,z,d,heq,hh⟩ := hw (step m (.man start))
  rw [epoch_embed, heq]
  exact ⟨.man start :: v,z,d,rfl,hh⟩

def initial : M := ⟨0,[],0,0⟩
def boundary (start : Nat) : Nat → M
 | 0 => initial
 | k+1 => run (boundary start k) (epoch (start+k))

theorem boundaries_good (start k : Nat) : good (boundary start k) := by
  induction k with
  | zero => exact ⟨zproof,zproof,by simp [boundary,initial]⟩
  | succ k ih => exact good_run ih _

theorem search (start : Nat) :
    Proof 3 ↔ ∃ k, Hit (boundary start k) (epoch (start+k)) := by
  constructor
  · intro hp
    obtain ⟨n,hn,hw⟩ := covers start hp
    refine ⟨n-start,?_⟩
    rw [Nat.add_sub_of_le hn]
    exact hw _
  · rintro ⟨k,hk⟩
    exact hit_sound (boundaries_good _ _) hk

#print axioms decode
#print axioms covers
#print axioms search
end CountUp
