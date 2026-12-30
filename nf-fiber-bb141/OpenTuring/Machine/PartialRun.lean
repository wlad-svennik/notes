module

public import Std

/-! Finite runs of deterministic partial transition systems. -/

@[expose] public section

namespace OpenTuring.PartialRun

variable {α : Type u} {β : Type v}

/-- Apply exactly `n` transitions, returning `none` immediately if a transition
is undefined. The remaining fuel is never traversed after the run stops. -/
def advance (next : α → Option α) : α → Nat → Option α
  | start, 0 => some start
  | start, n + 1 => (next start).bind (fun state => advance next state n)

@[simp] theorem advance_zero (next : α → Option α) (start : α) :
    advance next start 0 = some start := rfl

theorem advance_succ_left (next : α → Option α) (start : α) (n : Nat) :
    advance next start (n + 1) = (next start).bind (fun s => advance next s n) := rfl

@[simp] theorem advance_succ (next : α → Option α) (start : α) (n : Nat) :
    advance next start (n + 1) = (advance next start n).bind next := by
  induction n generalizing start with
  | zero => simp [advance]
  | succ n ih =>
    rw [advance_succ_left, advance_succ_left]
    cases next start with
    | none => rfl
    | some state => exact ih state

theorem advance_append (next : α → Option α) (start : α) (m n : Nat) :
    advance next start (m + n) = (advance next start m).bind (fun s => advance next s n) := by
  induction m generalizing start with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add, advance_succ_left, advance_succ_left]
    cases next start with
    | none => rfl
    | some state => exact ih state

theorem advance_join {next : α → Option α} {start middle finish : α} {m n : Nat}
    (first : advance next start m = some middle) (second : advance next middle n = some finish) :
    advance next start (m + n) = some finish := by
  rw [advance_append, first]
  exact second

/-- An absent configuration records an earlier undefined transition. -/
theorem none_iff (next : α → Option α) (start : α) (n : Nat) :
    advance next start n = none ↔
      ∃ m < n, ∃ s, advance next start m = some s ∧ next s = none := by
  induction n with
  | zero =>
    constructor
    · intro impossible; cases impossible
    · rintro ⟨m, lt, _⟩; exact (Nat.not_lt_zero m lt).elim
  | succ n ih =>
    rw [advance_succ]
    constructor
    · intro h
      cases e : advance next start n with
      | none =>
        obtain ⟨m, hm, s, hs, stop⟩ := ih.mp e
        exact ⟨m, Nat.lt_trans hm (Nat.lt_succ_self n), s, hs, stop⟩
      | some s =>
        exact ⟨n, Nat.lt_succ_self n, s, e, by simpa [e] using h⟩
    · rintro ⟨m, hm, s, hs, stop⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
      · rw [ih.mpr ⟨m, hlt, s, hs, stop⟩]
        rfl
      · simpa [hs] using stop

/-- Remove a successful prefix of a run ending at an undefined transition. -/
theorem remaining_of_halted_run {next : α → Option α} {start middle finish : α} {k n : Nat}
    (initialRun : advance next start k = some middle) (ran : advance next start n = some finish)
    (stopped : next finish = none) : k ≤ n ∧ advance next middle (n - k) = some finish := by
  have bound : k ≤ n := Nat.le_of_not_gt fun later => by
    have missing := (none_iff next start k).mpr ⟨n, later, finish, ran, stopped⟩
    rw [initialRun] at missing
    cases missing
  refine ⟨bound, ?_⟩
  have entire := advance_append next start k (n - k)
  rw [Nat.add_sub_of_le bound, ran, initialRun] at entire
  exact entire.symm

/-- A projection that commutes with each transition commutes with every finite run. -/
theorem advance_map {next : α → Option α} {step : β → Option β} (project : α → β)
    (commutes : ∀ s, (next s).map project = step (project s)) (start : α) (n : Nat) :
    (advance next start n).map project = advance step (project start) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance_succ, advance_succ]
    rw [← ih]
    cases e : advance next start n with
    | none => rfl
    | some s => exact commutes s

/-- A map preserving successful transitions preserves every successful finite run.
The target may continue at states where the source has no transition. -/
theorem advance_preserves {next : α → Option α} {step : β → Option β}
    (project : α → β)
    (preserves : ∀ {s t}, next s = some t → step (project s) = some (project t))
    {start finish : α} {n : Nat} (ran : advance next start n = some finish) :
    advance step (project start) n = some (project finish) := by
  induction n generalizing start with
  | zero => exact congrArg (Option.map project) ran
  | succ n ih =>
    rw [advance_succ_left] at ran ⊢
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    rw [preserves first]
    exact ih rest

/-- Stop after a finite number of successful transitions. -/
def Halts (next : α → Option α) (start : α) : Prop :=
  ∃ n finish, advance next start n = some finish ∧ next finish = none

/-- Termination together with a property of the final configuration. The final
state remains observable even though the next transition is undefined. -/
def HaltsWith (next : α → Option α) (start : α) (post : α → Prop) : Prop :=
  ∃ n finish, advance next start n = some finish ∧ next finish = none ∧ post finish

theorem HaltsWith.halts {next : α → Option α} {start : α} {post : α → Prop}
    (result : HaltsWith next start post) : Halts next start := by
  obtain ⟨n, finish, ran, stopped, _⟩ := result
  exact ⟨n, finish, ran, stopped⟩

theorem HaltsWith.mono {next : α → Option α} {start : α} {post result : α → Prop}
    (run : HaltsWith next start post) (implies : ∀ s, post s → result s) :
    HaltsWith next start result := by
  obtain ⟨n, finish, ran, stopped, output⟩ := run
  exact ⟨n, finish, ran, stopped, implies finish output⟩

@[simp] theorem haltsWith_true {next : α → Option α} {start : α} :
    HaltsWith next start (fun _ => True) ↔ Halts next start := by
  constructor
  · exact HaltsWith.halts
  · rintro ⟨n, finish, ran, stopped⟩
    exact ⟨n, finish, ran, stopped, trivial⟩

/-- Prepending a run retains the same result postcondition. -/
theorem HaltsWith.prepend {next : α → Option α} {start middle : α} {post : α → Prop}
    {n : Nat} (front : advance next start n = some middle)
    (rest : HaltsWith next middle post) : HaltsWith next start post := by
  obtain ⟨k, finish, ran, stopped, output⟩ := rest
  exact ⟨n + k, finish, advance_join front ran, stopped, output⟩

theorem haltsWith_iff_of_advance {next : α → Option α} {start middle : α}
    {n : Nat} (front : advance next start n = some middle) (post : α → Prop) :
    HaltsWith next start post ↔ HaltsWith next middle post := by
  constructor
  · rintro ⟨total, finish, ran, stopped, output⟩
    exact ⟨total - n, finish, (remaining_of_halted_run front ran stopped).2, stopped, output⟩
  · exact HaltsWith.prepend front

/-- A commuting projection transports terminal results as well as termination. -/
theorem haltsWith_map_iff {next : α → Option α} {step : β → Option β} (project : α → β)
    (commutes : ∀ s, (next s).map project = step (project s)) (start : α) (post : β → Prop) :
    HaltsWith next start (fun finish => post (project finish)) ↔
      HaltsWith step (project start) post := by
  constructor
  · rintro ⟨n, finish, ran, stopped, output⟩
    refine ⟨n, project finish, ?_, ?_, output⟩
    · rw [← advance_map project commutes, ran]; rfl
    · rw [← commutes, stopped]; rfl
  · rintro ⟨n, finish, ran, stopped, output⟩
    rw [← advance_map project commutes] at ran
    obtain ⟨original, sourceRun, same⟩ := Option.map_eq_some_iff.mp ran
    refine ⟨n, original, sourceRun, ?_, by simpa only [same] using output⟩
    have mapped : (next original).map project = none := by rw [commutes, same, stopped]
    exact Option.map_eq_none_iff.mp mapped

/-- Removing a successful prefix preserves and reflects eventual halting. -/
theorem halts_iff_of_advance {next : α → Option α} {start middle : α} {n : Nat}
    (front : advance next start n = some middle) : Halts next start ↔ Halts next middle := by
  constructor
  · rintro ⟨total, finish, ran, stop⟩
    exact ⟨total - n, finish, (remaining_of_halted_run front ran stop).2, stop⟩
  · rintro ⟨rest, finish, ran, stop⟩
    exact ⟨n + rest, finish, advance_join front ran, stop⟩

/-- A run halts precisely when some finite execution has no resulting state. -/
theorem halts_iff_exists_none {next : α → Option α} {start : α} :
    Halts next start ↔ ∃ n, advance next start n = none := by
  constructor
  · rintro ⟨n, finish, ran, stop⟩
    exact ⟨n + 1, (none_iff ..).mpr ⟨n, Nat.lt_succ_self _, finish, ran, stop⟩⟩
  · rintro ⟨n, stopped⟩
    obtain ⟨m, _, finish, ran, stop⟩ := (none_iff ..).mp stopped
    exact ⟨m, finish, ran, stop⟩

/-- A total clock for a partial system: once no step is defined, the current
state is retained. This does not execute an additional terminal action. -/
def freeze (next : α → Option α) : Nat → α → α
  | 0, x => x
  | n + 1, x => freeze next n ((next x).getD x)

theorem freeze_succ (next : α → Option α) (n : Nat) (x : α) :
    freeze next (n + 1) x = (next (freeze next n x)).getD (freeze next n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih ((next x).getD x)

/-- At time `n`, the frozen clock's next transition is exactly the result
of trying to execute `n + 1` partial steps, including after a halt. -/
theorem advance_freeze (next : α → Option α) (n : Nat) (x : α) :
    advance next x (n + 1) = next (freeze next n x) := by
  induction n with
  | zero => simp [freeze]
  | succ n ih =>
    rw [advance_succ, ih, freeze_succ]
    cases step : next (freeze next n x) <;> simp [step]

theorem freeze_of_advance {next : α → Option α} {n : Nat} {x y : α}
    (ran : advance next x n = some y) : freeze next n x = y := by
  cases n with
  | zero => exact Option.some.inj ran
  | succ n => rw [freeze_succ, ← advance_freeze next n x, ran]; rfl

/-- Recover the original step count only at an active endpoint. A frozen
terminal state might already have been reached at an earlier time. -/
theorem advance_of_freeze {next : α → Option α} {n : Nat} {x y : α}
    (eq : freeze next n x = y) (active : next y ≠ none) :
    advance next x n = some y := by
  cases ran : advance next x n with
  | none =>
    apply False.elim
    apply active
    rw [← eq, ← advance_freeze next n x, advance_succ, ran]
    rfl
  | some z => rw [← freeze_of_advance ran, eq]

theorem halts_iff_freeze (next : α → Option α) (x : α) :
    Halts next x ↔ ∃ n, next (freeze next n x) = none := by
  rw [halts_iff_exists_none]
  constructor
  · rintro ⟨_ | n, stop⟩
    · cases stop
    · exact ⟨n, (advance_freeze next n x).symm.trans stop⟩
  · rintro ⟨n, stop⟩
    exact ⟨n + 1, (advance_freeze next n x).trans stop⟩

/-- A commuting step map preserves and reflects halting on each source state. -/
theorem halts_map_iff {next : α → Option α} {step : β → Option β} (project : α → β)
    (commutes : ∀ s, (next s).map project = step (project s)) (start : α) :
    Halts next start ↔ Halts step (project start) := by
  simp only [halts_iff_exists_none, ← advance_map project commutes, Option.map_eq_none_iff]

/-- Lift a one-step invariant through any successful run. -/
theorem invariant {next : α → Option α} {P : α → Prop}
    (step : ∀ {s t}, P s → next s = some t → P t) {start finish : α}
    (initial : P start) {n : Nat} (run : advance next start n = some finish) : P finish := by
  induction n generalizing start with
  | zero => cases Option.some.inj run; exact initial
  | succ n ih =>
    rw [advance_succ_left] at run
    cases h : next start with
    | none => simp [h] at run
    | some s => exact ih (step initial h) (by simpa [h] using run)

/-- Revisiting the same complete configuration after a positive number of steps
gives arbitrarily long runs and excludes a halt. -/
theorem not_halts_of_repeat {next : α → Option α} {s : α} {period : Nat}
    (positive : 0 < period) (loop : advance next s period = some s) : ¬ Halts next s := by
  have repeatRun (k : Nat) : advance next s (k * period) = some s := by
    induction k with
    | zero => simp only [Nat.zero_mul, advance_zero]
    | succ k ih => simpa only [Nat.succ_mul] using advance_join ih loop
  rintro ⟨n, terminal, run, stopped⟩
  have enough : n < (n + 1) * period := Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
    (Nat.le_mul_of_pos_right _ positive)
  have absent := (none_iff next s _).mpr ⟨n, enough, terminal, run, stopped⟩
  rw [repeatRun] at absent
  contradiction

end OpenTuring.PartialRun
