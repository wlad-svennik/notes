import Trace
import Closed
import Classic

/-!
# Quantitative instruction reflection for the literal release machines

R. Gutin, 14 December 2026.

Unlike an unbounded halting equivalence, `hit_within` bounds the number of
abstract register instructions by the supplied physical halting time.
`register_bound` then bounds every register by its initial bound plus that
instruction count.  The source is identical for the NF130, AxCount141 and
CS149 releases; each is checked against its own literal controller closure.
-/

namespace Wall
open Unary
set_option maxRecDepth 30000

abbrev terminal : Nat := NFCS.Binary.compact.states

/-- An active nonterminal instruction has a nonterminal physical state.
Only the present program counter is needed, not global abstract nonhalting. -/
theorem active_live {g : Graph} {s : State} {a : Cell} {p : Nat}
    (e : active g s.1 s.2 p a) (ne : s.1 ≠ g.halt) :
    a.q ≠ terminal := by
  rw [active, ite_eq_right ne] at e
  obtain ⟨m, t, u⟩ := e.2.2 0
  intro halt
  rw [absorbed (s := lift a 0) halt] at u
  have q : a.q = (g.node s.1).sel := congrArg Boot.Ray.q u
  have slot := (g.node s.1).j.isLt
  have large : 24 < terminal := by decide +kernel
  unfold Node.sel selector base at q
  split at q <;> omega

/-- If the first `n+1` abstract boundaries are live, some live physical
boundary occurs at time at least `n`. Each advance has positive duration. -/
theorem live_boundary {g : Graph} (hg : Closed g)
    {s : State} {a : Cell} {p : Nat}
    (e : active g s.1 s.2 p a) (n : Nat)
    (alive : ∀ j, j ≤ n → (walk g j s).1 ≠ g.halt) (x : Int) :
    ∃ t, n ≤ t ∧ (Boot.run t (lift a x)).q ≠ terminal := by
  induction n generalizing s a p x with
  | zero =>
    exact ⟨0, Nat.le_refl _, active_live e (alive 0 (Nat.le_refl _))⟩
  | succ n ih =>
    have first : s.1 ≠ g.halt := alive 0 (Nat.zero_le _)
    obtain ⟨b, pad, progress, nextActive⟩ := advance hg s e first
    obtain ⟨m, hm, offset, equation⟩ := progress x
    have later : ∀ j, j ≤ n → (walk g j (next g s)).1 ≠ g.halt := by
      intro j hj
      exact alive (j+1) (Nat.succ_le_succ hj)
    obtain ⟨t, ht, live⟩ := ih nextActive later offset
    refine ⟨m+t, by omega, ?_⟩
    rw [Boot.add, equation]
    exact live

/-- A physical halt by `t` forces an abstract halt after at most `t`
register instructions. A continuing abstract instruction cannot consume
zero physical steps. -/
theorem hit_within {g : Graph} (hg : Closed g)
    {s : State} {a : Cell} {p : Nat}
    (e : active g s.1 s.2 p a) (x : Int) {t : Nat}
    (halt : (Boot.run t (lift a x)).q = terminal) :
    ∃ j, j ≤ t ∧ (walk g j s).1 = g.halt := by
  classical
  apply Classical.byContradiction
  intro missing
  have alive : ∀ j, j ≤ t → (walk g j s).1 ≠ g.halt := by
    intro j hj eq
    exact missing ⟨j, hj, eq⟩
  obtain ⟨u, hu, live⟩ := live_boundary hg e t alive x
  exact (Unary.live_prefix live t hu) halt

/-- A single increment or conditional decrement increases no register
by more than one. -/
theorem upd_bound {v : Regs} {B : Nat}
    (bound : ∀ j, v j ≤ B) (i : Slot) (b : Bool) :
    ∀ j, upd v i b j ≤ B+1 := by
  intro j
  unfold upd
  split
  · cases b <;> simp only [after, Bool.false_eq_true, ↓reduceIte]
    · have hi := bound i
      omega
    · exact Nat.succ_le_succ (bound i)
  · exact Nat.le_trans (bound j) (Nat.le_succ _)

theorem next_bound (g : Graph) {s : State} {B : Nat}
    (bound : ∀ j, s.2 j ≤ B) :
    ∀ j, (next g s).2 j ≤ B+1 :=
  upd_bound bound _ _

/-- The literal register program has linear register growth in its own
instruction count, independently of the branch sequence. -/
theorem register_bound (g : Graph) (n : Nat) {s : State} {B : Nat}
    (bound : ∀ j, s.2 j ≤ B) :
    ∀ j, (walk g n s).2 j ≤ B+n := by
  induction n generalizing s B with
  | zero => exact bound
  | succ n ih =>
    intro j
    have h := ih (next_bound g bound) j
    change (walk g n (next g s)).2 j ≤ B+(n+1)
    omega

/-- Bounded register records for the complete abstract prefix witnessing
a physical halt. This also bounds every intermediate abstract register. -/
theorem bounded_register_halt {g : Graph} (hg : Closed g)
    {s : State} {a : Cell} {p B t : Nat}
    (e : active g s.1 s.2 p a) (bound : ∀ j, s.2 j ≤ B) (x : Int)
    (halt : (Boot.run t (lift a x)).q = terminal) :
    ∃ j, j ≤ t ∧ (walk g j s).1 = g.halt ∧
      ∀ k, k ≤ j → ∀ r, (walk g k s).2 r ≤ B+t := by
  obtain ⟨j, hj, hit⟩ := hit_within hg e x halt
  refine ⟨j, hj, hit, ?_⟩
  intro k hk r
  have h := register_bound g k bound r
  omega

/-- Instantiate the quantitative theorem with the actual release controller
and its kernel-checked closure proof. -/
theorem release_bounded_register_halt
    {s : State} {a : Cell} {p B t : Nat}
    (e : active program s.1 s.2 p a) (bound : ∀ j, s.2 j ≤ B) (x : Int)
    (halt : (Boot.run t (lift a x)).q = terminal) :
    ∃ j, j ≤ t ∧ (walk program j s).1 = program.halt ∧
      ∀ k, k ≤ j → ∀ r, (walk program k s).2 r ≤ B+t :=
  bounded_register_halt ready e bound x halt

#print axioms active_live
#print axioms live_boundary
#print axioms hit_within
#print axioms register_bound
#print axioms release_bounded_register_halt

end Wall
