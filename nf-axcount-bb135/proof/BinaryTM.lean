import Std

/-! Executable semantics of deterministic binary machines on a two-way infinite,
initially finitely supported tape. The least significant bit of `right` is
under the head. The least significant bit of `left` is immediately to its left.
Leading zeros in either natural number represent the infinite blank ends. -/
namespace NFCS.Binary

inductive Move where
  | left
  | right
  deriving DecidableEq, Repr

structure Instr where
  write : Bool
  move : Move
  next : Nat
  deriving DecidableEq, Repr

structure Table where
  /-- Row index is twice the numbered working state plus the read bit. -/
  rows : Array Instr

def Table.states (t : Table) : Nat := t.rows.size / 2

def Table.fetch (t : Table) (q b : Nat) : Instr :=
  (t.rows[2 * q + b]?).getD ⟨false, .right, t.states⟩

structure Config where
  q : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def step (t : Table) (c : Config) : Config :=
  if c.q < t.states then
    let i := t.fetch c.q (c.right % 2)
    match i.move with
    | .right => ⟨i.next, 2 * c.left + i.write.toNat, c.right / 2⟩
    | .left => ⟨i.next, c.left / 2, c.left % 2 + 2 * (i.write.toNat + 2 * (c.right / 2))⟩
  else c

def run (t : Table) : Nat → Config → Config
  | 0, c => c
  | k + 1, c => run t k (step t c)

def Halts (t : Table) (c : Config) : Prop :=
  ∃ k, (run t k c).q = t.states

theorem run_add (t : Table) (a b : Nat) (c : Config) :
    run t (a + b) c = run t b (run t a c) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih => simpa only [Nat.succ_add, run] using ih (step t c)

theorem run_from_halt (t : Table) (c : Config) (h : c.q = t.states) (k : Nat) :
    run t k c = c := by
  have hs : step t c = c := by simp [step, h]
  induction k with
  | zero => rfl
  | succ k ih => simpa only [run, hs] using ih

/-- A zero-preserving right-moving self-loop runs forever when the entire
current and right-hand ray is zero, for every finite tape to the left. -/
theorem right_scan (t : Table) (q : Nat) (hq : q < t.states)
    (loop : t.fetch q 0 = ⟨false, .right, q⟩) (k l : Nat) :
    (run t k ⟨q, l, 0⟩).q = q ∧ (run t k ⟨q, l, 0⟩).right = 0 := by
  induction k generalizing l with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    simpa [run, step, hq, loop] using ih (2 * l)

/-- Reaching this scan after any number of steps rules out halting at every
time, including any earlier time, since the operational halt is absorbing. -/
theorem no_halt_of_right_scan (t : Table) (start : Config) (q n l : Nat)
    (hq : q < t.states) (loop : t.fetch q 0 = ⟨false, .right, q⟩)
    (trace : run t n start = ⟨q, l, 0⟩) : ¬ Halts t start := by
  rintro ⟨k, hk⟩
  have h1 : (run t (k+n) start).q = t.states := by
    rw [run_add, run_from_halt t (run t k start) hk n]
    exact hk
  have h2 : (run t (n+k) start).q = q := by
    rw [run_add, trace]
    exact (right_scan t q hq loop k l).1
  rw [Nat.add_comm k n, h2] at h1
  exact (Nat.ne_of_lt hq) h1

def haltEdges (t : Table) : Nat :=
  t.rows.foldl (fun a i => if i.next == t.states then a + 1 else a) 0

def validRows (t : Table) : Bool :=
  t.rows.all (fun i => i.next ≤ t.states)

def follow (t : Table) (q : Nat) : List Bool → Nat
  | [] => q
  | b :: bs => follow t (t.fetch q (if b then 1 else 0)).next bs

/-- Reachability in the two-edge control graph, independent of whether any
single initial tape realizes the path. Every step begins at a working state. -/
inductive Accessible (t : Table) : Nat → Prop
  | initial : Accessible t 0
  | transition {q : Nat} (prior : Accessible t q) (working : q < t.states) (b : Bool) :
      Accessible t (t.fetch q (if b then 1 else 0)).next

/-- `some p` is an explicit path from state zero. Numbered states stop at the
separate halt label. A table must have all row targets bounded for this test. -/
def followWorking (t : Table) : Nat → List Bool → Option Nat
  | q, [] => some q
  | q, b :: bs => if q < t.states then
      followWorking t (t.fetch q (if b then 1 else 0)).next bs else none

theorem reachable_of_path (t : Table) (q z : Nat) (p : List Bool)
    (hq : Accessible t q) (h : followWorking t q p = some z) : Accessible t z := by
  induction p generalizing q with
  | nil =>
    have e : q = z := by simpa [followWorking] using h
    exact e ▸ hq
  | cons b bs ih =>
    by_cases hw : q < t.states
    · have hh : followWorking t (t.fetch q (if b then 1 else 0)).next bs = some z := by
        simpa [followWorking, hw] using h
      exact ih _ (.transition hq hw b) hh
    · simp [followWorking, hw] at h

/-- `111110` starting under the head, repeated left to right. -/
def returnBlocks : Nat → Nat
  | 0 => 0
  | k+1 => 31 + 64 * returnBlocks k

/-- Exact relative starting support of both 166-state proof recognizers.
The head is on cell zero in numbered state zero. The right-hand support starts
with the 49-bit header at cell one. The left-hand unary registers are STREAM=n
and seven zeros, with the low bit of the left stack blank. -/
def proofInput (n k : Nat) : Config :=
  ⟨0, 2 * (2^(n+1)-1) + 2^(n+3) * 5461,
      2 * 275702540664831 + 2^50 * returnBlocks k⟩

end NFCS.Binary
