module
public import TenMachines.Timing

/-! Carry exact prefix savings through an unbounded computation. -/
@[expose] public section
namespace TenMachines
open OpenTuring.Machine.Packed OpenTuring.PartialRun

def EndsAt (m : TM) (n : Nat) (y : Configuration) : Prop :=
  advance (step m) blank n = some y ∧ step m y = none

/-- Every terminating original run has a revised run with the same entire
terminal configuration. Each additional contraction saves another two steps. -/
def Saves (slow fast : TM) (front saved : Nat) : Prop :=
  ∀ m y, EndsAt slow m y → ∃ n k,
    EndsAt fast n y ∧ front < n ∧ k ≤ n - front ∧ m = n + saved + 2*k

theorem saves_after {slow fast : TM} {a b d : Nat} {x : Configuration}
    (cert : Certificate slow fast)
    (old : advance (step slow) blank a = some x)
    (new : advance (step fast) blank b = some x)
    (delta : a = b + d) (v : valid x) (live : x.state < fast.workingStates) :
    Saves slow fast b d := by
  rintro m y ⟨run,halt⟩
  have out : HaltsWith (step slow) blank (fun z => z = y) :=
    ⟨m,y,run,halt,rfl⟩
  obtain ⟨n,_,r,h,rfl⟩ := (terminal_iff cert _).mpr out
  obtain ⟨le,rest⟩ := remaining_of_halted_run new r h
  have lt : b < n := by
    apply Nat.lt_of_le_of_ne le
    rintro rfl
    have e := Option.some.inj (new.symm.trans r)
    rw [← e] at h
    exact (Nat.not_le.mpr live) ((inactive _ _).mp h)
  obtain ⟨k,hk,t⟩ := times cert v rest
  have joined := advance_join old t
  have l := (remaining_of_halted_run joined run halt).1
  have u := (remaining_of_halted_run run joined halt).1
  exact ⟨n,k,⟨r,h⟩,lt,hk,by omega⟩

/-- The nearest register block has one more one than its stored value.
A zero separates it from the next block. -/
def fileBits : List Nat → Nat
  | [] => 0
  | v::vs => 2^(v+1)-1 + 2^(v+2) * fileBits vs

/-- Controller address and the two distinct seven-register frames.
The fixed right word contains bit 39, the trailer and the suffix 001. -/
def frame (address pad : Nat) (registers : List Nat) : Configuration :=
  ⟨127, (2^39-1-address/2) + 2^39 * (2^pad-1 + 2^(pad+2) * fileBits registers),
   9890 + (1-address%2)⟩

def nfFrame := frame 598 443 [0,0,9,0,30,0,49]
def otherFrame := frame 342 444 [0,0,9,0,31,0,49]

end TenMachines
