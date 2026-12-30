module
public import OpenTuring.Machine.PartialRun
@[expose] public section

namespace OpenTuring.Machine.Simulation

open OpenTuring.PartialRun

inductive Terminates {State : Type u} (next : State → Option State) : State → Prop where
  | stop : next s = none → Terminates next s
  | advance : next s = some t → Terminates next t → Terminates next s

/-- Inductive termination is equivalent to reaching an undefined step in finite time. -/
theorem Terminates.iff_halts {S : Type u} (next : S → Option S) (s : S) :
    Terminates next s ↔ Halts next s := by
  constructor
  · intro h
    induction h with
    | stop stopped => exact ⟨0, _, rfl, stopped⟩
    | advance edge _ ih =>
      obtain ⟨n, terminal, ran, stopped⟩ := ih
      exact ⟨n + 1, terminal, by rw [advance_succ_left, edge]; exact ran, stopped⟩
  · rintro ⟨n, terminal, ran, stopped⟩
    induction n generalizing s with
    | zero => cases Option.some.inj ran; exact .stop stopped
    | succ n ih =>
      rw [advance_succ_left] at ran
      cases edge : next s with
      | none => simp [edge] at ran
      | some t => exact .advance edge (ih t (by simpa [edge] using ran))

theorem Terminates.map_iff {X : Type u} {Y : Type v} {small : X → Option X} {large : Y → Option Y}
    (project : X → Y) (valid : X → Prop)
    (same : ∀ x, valid x → (small x).map project = large (project x))
    (preserved : ∀ {x x'}, valid x → small x = some x' → valid x')
    {x : X} (hx : valid x) :
    Terminates small x ↔ Terminates large (project x) := by
  constructor
  · intro h
    induction h with
    | stop stopped =>
      have eq := same _ hx
      rw [stopped] at eq
      exact .stop eq.symm
    | advance next _ ih =>
      have eq := same _ hx
      rw [next, Option.map_some] at eq
      exact .advance eq.symm (ih (preserved hx next))
  · intro h
    generalize eq : project x = y at h
    induction h generalizing x with
    | stop stopped =>
      have equation := same _ hx
      rw [eq, stopped] at equation
      cases next : small x with
      | none => exact .stop next
      | some x' => simp [next] at equation
    | advance next _ ih =>
      have equation := same _ hx
      rw [eq, next] at equation
      cases source : small x with
      | none => simp [source] at equation
      | some x' =>
        exact .advance source (ih (preserved hx source) (by simpa [source] using equation))

/-- A step map only needs to commute on a preserved set of valid configurations. -/
theorem halts_map_iff_of_invariant {S : Type u} {T : Type v}
    {source : S → Option S} {target : T → Option T} (project : S → T) (valid : S → Prop)
    (same : ∀ s, valid s → (source s).map project = target (project s))
    (preserved : ∀ {s t}, valid s → source s = some t → valid t)
    {s : S} (hs : valid s) : Halts source s ↔ Halts target (project s) := by
  simpa only [Terminates.iff_halts] using Terminates.map_iff project valid same preserved hs

/-- Each defined source transition consumes a positive finite target segment.
No condition is imposed on undefined source transitions. -/
structure ForwardSimulation {S : Type u} {C : Type v}
    (source : S → Option S) (target : C → Option C) (frame : S → C → Prop) : Prop where
  advance : ∀ {s t c}, frame s c → source s = some t →
    ∃ n d, 0 < n ∧ PartialRun.advance target c n = some d ∧ frame t d

/-- A source instruction consumes a nonempty finite segment of the target run.
The exit frame can depend on the entry frame. In particular, untouched tape
can be carried through the relation. -/
structure SegmentSimulation {S : Type u} {C : Type v} (source : S → Option S) (target : C → Option C)
    (frame : S → C → Prop) : Prop where
  halt : ∀ {s c}, frame s c → source s = none → Halts target c
  advance : ∀ {s t c}, frame s c → source s = some t →
    ∃ n d, 0 < n ∧ PartialRun.advance target c n = some d ∧ frame t d

variable {S : Type u} {C : Type v} {source : S → Option S} {target : C → Option C} {frame : S → C → Prop}

/-- A complete segment simulation also supplies the finite-prefix interface. -/
theorem SegmentSimulation.toForward (simulation : SegmentSimulation source target frame) :
    ForwardSimulation source target frame := ⟨simulation.advance⟩

/-- Lift a finite source run without interpreting its endpoint as a halt. -/
theorem ForwardSimulation.lift_run (simulation : ForwardSimulation source target frame)
    {s t c} {n : Nat} (represented : frame s c)
    (run : PartialRun.advance source s n = some t) :
    ∃ k d, n ≤ k ∧ PartialRun.advance target c k = some d ∧ frame t d := by
  induction n generalizing s c with
  | zero =>
      obtain rfl := Option.some.inj run
      exact ⟨0, c, Nat.le_refl 0, rfl, represented⟩
  | succ n ih =>
      rw [PartialRun.advance_succ_left] at run
      cases edge : source s with
      | none => simp [edge] at run
      | some middle =>
          obtain ⟨first, afterFirst, positive, firstRun, firstFrame⟩ := simulation.advance represented edge
          obtain ⟨last, result, bound, lastRun, resultFrame⟩ := ih firstFrame (by simpa [edge] using run)
          exact ⟨first + last, result, by omega, PartialRun.advance_join firstRun lastRun, resultFrame⟩

/-- Compose finite-prefix interfaces through an arbitrary intermediate frame. -/
theorem ForwardSimulation.comp {D : Type w} {next : D → Option D} {output : C → D → Prop}
    (first : ForwardSimulation source target frame) (second : ForwardSimulation target next output) :
    ForwardSimulation source next (fun s d => ∃ c, frame s c ∧ output c d) where
  advance := by
    rintro s t d ⟨c, represented, related⟩ step
    obtain ⟨n, middle, positive, run, middleFrame⟩ := first.advance represented step
    obtain ⟨k, result, bound, resultRun, resultFrame⟩ := second.lift_run related run
    exact ⟨k, result, Nat.lt_of_lt_of_le positive bound, resultRun, middle, middleFrame, resultFrame⟩

/-- Forward halting only needs finite segments. Zero-cost instructions are allowed. -/
theorem halts_of_segments
    (halt : ∀ {s c}, frame s c → source s = none → Halts target c)
    (advanceStep : ∀ {s t c}, frame s c → source s = some t →
      ∃ n d, advance target c n = some d ∧ frame t d)
    {s c} (h : Terminates source s) (hf : frame s c) : Halts target c := by
  induction h generalizing c with
  | stop hs => exact halt hf hs
  | advance hs _ ih =>
    obtain ⟨n, d, first, next⟩ := advanceStep hf hs
    obtain ⟨k, terminal, last, stopped⟩ := ih next
    exact ⟨n + k, terminal, advance_join first last, stopped⟩

namespace SegmentSimulation

/-- A fast step may skip a finite slow prefix, then execute the next slow
transition. If that transition is undefined, the slow run halts at the
prefix endpoint, not necessarily at the fast machine's current state. -/
theorem of_prefix {fast slow : S → Option S}
    (prefixRun : ∀ x, ∃ n y, PartialRun.advance slow x n = some y ∧ fast x = slow y) :
    SegmentSimulation fast slow Eq where
  halt := by
    rintro x _ rfl stopped
    obtain ⟨n, y, ran, same⟩ := prefixRun x
    exact ⟨n, y, ran, same.symm.trans stopped⟩
  advance := by
    rintro x t _ rfl moved
    obtain ⟨n, y, ran, same⟩ := prefixRun x
    refine ⟨n + 1, t, Nat.zero_lt_succ _, ?_, rfl⟩
    rw [advance_succ, ran]
    exact same.symm.trans moved

variable (sim : SegmentSimulation source target frame)
include sim

theorem runs_at_least (fuel : Nat) {s c} (hf : frame s c) (infinite : ¬ Terminates source s) :
    ∃ n d, fuel ≤ n ∧ PartialRun.advance target c n = some d := by
  induction fuel generalizing s c with
  | zero => exact ⟨0, c, Nat.le_refl 0, rfl⟩
  | succ fuel ih =>
    cases hs : source s with
    | none => exact (infinite (.stop hs)).elim
    | some t =>
      obtain ⟨n, d, positive, first, next⟩ := sim.advance hf hs
      obtain ⟨k, tail, hk, last⟩ := ih next (fun ht => infinite (.advance hs ht))
      exact ⟨n + k, tail, by omega, advance_join first last⟩

/-- Positive duration rules out infinitely many source steps before a target halt. -/
theorem halts_iff {s c} (hf : frame s c) : Halts target c ↔ Halts source s := by
  rw [← Terminates.iff_halts source s]
  constructor
  · rintro ⟨n, terminal, run, stop⟩
    induction n using Nat.strongRecOn generalizing s c with
    | ind n ih =>
      cases edge : source s with
      | none => exact .stop edge
      | some t =>
        obtain ⟨k, d, positive, initialRun, related⟩ := sim.advance hf edge
        obtain ⟨bound, rest⟩ := remaining_of_halted_run initialRun run stop
        have shorter := Nat.sub_lt (Nat.lt_of_lt_of_le positive bound) positive
        apply Terminates.advance edge
        apply ih (n - k) shorter (s := t) (c := d) <;> assumption
  · intro h
    apply halts_of_segments (frame := frame) sim.halt _ h hf
    intro s t c h hs
    obtain ⟨n, d, _, first, next⟩ := sim.advance h hs
    exact ⟨n, d, first, next⟩

end SegmentSimulation

namespace SegmentSimulation

/-- Lift a finite source run while retaining the output frame and a lower
bound on the number of target transitions. -/
theorem lift_run (sim : SegmentSimulation source target frame) {s t c} {n : Nat}
    (hf : frame s c) (run : PartialRun.advance source s n = some t) :
    ∃ k d, n ≤ k ∧ PartialRun.advance target c k = some d ∧ frame t d :=
  sim.toForward.lift_run hf run

/-- Compose two simulations by relating the source and target through a
common intermediate configuration. -/
theorem comp {D : Type w} {next : D → Option D} {output : C → D → Prop}
    (first : SegmentSimulation source target frame) (second : SegmentSimulation target next output) :
    SegmentSimulation source next (fun s d => ∃ c, frame s c ∧ output c d) where
  halt := by
    rintro s d ⟨c, left, right⟩ stopped
    exact (second.halts_iff right).mpr (first.halt left stopped)
  advance := (first.toForward.comp second.toForward).advance

end SegmentSimulation
/-- Segment refinement with an explicit relation between source and target
terminal results. The nonterminal frame may differ from the terminal relation. -/
structure ResultSimulation {S : Type u} {C : Type v}
    (source : S → Option S) (target : C → Option C)
    (frame result : S → C → Prop) : Prop where
  halt : ∀ {s c}, frame s c → source s = none → HaltsWith target c (result s)
  advance : ∀ {s t c}, frame s c → source s = some t →
    ∃ n d, 0 < n ∧ PartialRun.advance target c n = some d ∧ frame t d

namespace ResultSimulation

variable {result : S → C → Prop}

/-- Forgetting a result guarantee gives the ordinary segment simulation. -/
theorem toSegmentSimulation (sim : ResultSimulation source target frame result) :
    SegmentSimulation source target frame :=
  ⟨fun related stopped => (sim.halt related stopped).halts, sim.advance⟩

/-- Transfer any source postcondition while retaining the terminal result relation. -/
theorem transfer (sim : ResultSimulation source target frame result)
    {s : S} {c : C} {post : S → Prop} (related : frame s c)
    (run : HaltsWith source s post) :
    HaltsWith target c (fun finish => ∃ terminal, post terminal ∧ result terminal finish) := by
  obtain ⟨n, terminal, ran, stopped, output⟩ := run
  obtain ⟨k, intermediate, _, targetRun, terminalFrame⟩ :=
    sim.toSegmentSimulation.lift_run related ran
  exact ((sim.halt terminalFrame stopped).mono (fun finish value => ⟨terminal, output, value⟩)).prepend targetRun

/-- Compose result-preserving refinements through a shared intermediate state. -/
theorem comp {D : Type w} {next : D → Option D} {middleFrame middleResult : C → D → Prop}
    (first : ResultSimulation source target frame result)
    (second : ResultSimulation target next middleFrame middleResult) :
    ResultSimulation source next
      (fun s d => ∃ c, frame s c ∧ middleFrame c d)
      (fun s d => ∃ c, result s c ∧ middleResult c d) where
  halt := by
    rintro s d ⟨c, left, right⟩ stopped
    exact second.transfer right (first.halt left stopped)
  advance := (first.toSegmentSimulation.comp second.toSegmentSimulation).advance

end ResultSimulation
end OpenTuring.Machine.Simulation
