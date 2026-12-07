import ReadBinaryTable

namespace NFCS.Binary.GuardFork
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- The published 171-state rank candidate, numbered with its blank start first,
followed by the other working native labels in increasing order and halt last. -/
def baseline : Table := binaryTable% (include_str "GuardRank171.tm")

/-- The three-row fork. The first two rows install native 139 as a selector.
The instruction at native 139 reading one may be chosen completely freely. -/
def model : Table := ⟨(baseline.rows.set! 96 ⟨true,.right,113⟩).set! 226 ⟨true,.right,52⟩⟩
def candidate (choice : Instr) : Table := ⟨model.rows.setIfInBounds 227 choice⟩

/-- Empty right tally at native 139, head at cell 50, the 50-bit control word
553604104585215 in cells 0–49, twenty padding marks and eight zero registers. -/
def zeroTally : Config := ⟨113, 103161276409908117104491454, 0⟩

/-- The documented return has placed one tally mark under the head. -/
def expected : Config := ⟨25,103161276409908117104491454,1⟩
theorem baseline_returns : run baseline 2 zeroTally = expected := by decide +kernel

private theorem size_eq (choice : Instr) : (candidate choice).states=model.states := by
  simp [candidate,Table.states]

private theorem fetch_eq (choice : Instr) (q b : Nat) (off : 2*q+b≠227) :
    (candidate choice).fetch q b=model.fetch q b := by
  unfold Table.fetch
  rw [size_eq]
  change ((model.rows.setIfInBounds 227 choice)[2*q+b]?).getD _=_
  simp only [Array.getElem?_setIfInBounds, Ne.symm off, ↓reduceIte]

private theorem step_eq (choice : Instr) (c : Config) (off : 2*c.q+c.right%2≠227) :
    step (candidate choice) c=step model c := by
  simp only [step,size_eq,fetch_eq choice c.q (c.right%2) off]

private def clean : Nat → Config → Bool
  | 0,_ => true
  | n+1,c => if 2*c.q+c.right%2=227 ∨ c=expected then false else clean n (step model c)

private theorem valid_prefix (choice : Instr) (n : Nat) (c : Config) (h : clean n c=true) :
    run (candidate choice) n c=run model n c ∧ ∀ i<n, run (candidate choice) i c≠expected := by
  induction n generalizing c with
  | zero => exact ⟨rfl,by intro i hi;omega⟩
  | succ n ih =>
    change (if 2*c.q+c.right%2=227 ∨ c=expected then false else clean n (step model c))=true at h
    split at h
    · contradiction
    · rename_i free
      have same := step_eq choice c (fun eq => free (Or.inl eq))
      obtain ⟨arrives,misses⟩ := ih (step model c) h
      refine ⟨?_,?_⟩
      · simpa only [run,same] using arrives
      · intro i hi
        cases i with
        | zero => exact fun eq => free (Or.inr eq)
        | succ i => simpa only [run,same] using misses i (by omega)

private theorem prefix_ok : clean 421 zeroTally=true := by decide +kernel
private theorem reached : run model 421 zeroTally=⟨33,3301274181912648618828820402,0⟩ := by decide +kernel

theorem escape_trace (choice : Instr) : run (candidate choice) 421 zeroTally =
    ⟨33,3301274181912648618828820402,0⟩ :=
  ((valid_prefix choice _ _ prefix_ok).1).trans reached

private theorem scan_live (choice : Instr) : 33 < (candidate choice).states := by
  rw [size_eq];decide +kernel
private theorem scan_row (choice : Instr) :
    (candidate choice).fetch 33 0 = ⟨false,.right,33⟩ := by
  rw [fetch_eq choice 33 0 (by decide)];decide +kernel

/-- All choices of the third instruction fail this particular required return. -/
theorem zero_tally_never_returns (choice : Instr) (k : Nat) :
    run (candidate choice) k zeroTally ≠ expected := by
  by_cases early : k<421
  · exact (valid_prefix choice _ _ prefix_ok).2 k early
  · have atTime : k=421+(k-421) := by omega
    rw [atTime, run_add, escape_trace]
    have h := (right_scan _ 33 (scan_live choice) (scan_row choice) (k-421) 3301274181912648618828820402).1
    intro meets
    rw [meets] at h
    contradiction

theorem zero_tally_never_halts (choice : Instr) : ¬Halts (candidate choice) zeroTally :=
  no_halt_of_right_scan _ _ 33 421 3301274181912648618828820402 (scan_live choice) (scan_row choice) (escape_trace choice)

#print axioms baseline_returns
#print axioms escape_trace
#print axioms zero_tally_never_returns
#print axioms zero_tally_never_halts
end NFCS.Binary.GuardFork
