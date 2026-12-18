import Numerical
import Serialize
import Startup

/-! The physical reduction uses the earlier 147-state table, in its original numbering.
This checks a table edit. Correctness of the new program is proved separately. -/
open NFCS.Binary
namespace Reduction146
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def earlier : Table := classicTable% (include_str "reference147.tm")
theorem exact_reference : render earlier = (include_str "reference147.tm") := by rfl
theorem counts : earlier.states = 147 ∧ compact.states = 146 ∧
    earlier.rows.size = 294 ∧ compact.rows.size = 292 := by decide +kernel
theorem changed_transition :
    earlier.fetch 137 1 = ⟨true,.left,136⟩ ∧
    compact.fetch 136 1 = ⟨true,.left,74⟩ := by decide +kernel

/-- Recover an old state number from a surviving new one. -/
def expand (q : Nat) := if q < 136 then q else q+1

/-- Redirect precisely row (137,1), then close the gap at state 136. -/
def target (q b : Nat) : Nat :=
  if q = 137 ∧ b = 1 then 74 else (earlier.fetch q b).next

def Edited (q b : Nat) : Prop :=
  let i := earlier.fetch (expand q) b
  let t := target (expand q) b
  t ≠ 136 ∧ compact.fetch q b = ⟨i.write,i.move,if 136 < t then t-1 else t⟩

instance (q b : Nat) : Decidable (Edited q b) := by unfold Edited; infer_instance

private theorem all_rows : (List.range 292).all
    (fun j => decide (Edited (j/2) (j%2))) = true := by decide +kernel

theorem reduction (q b : Nat) (hq : q < 146) (hb : b < 2) : Edited q b := by
  have h := of_decide_eq_true (List.all_eq_true.mp all_rows (2*q+b)
    (List.mem_range.mpr (by omega)))
  change Edited ((2*q+b)/2) ((2*q+b)%2) at h
  rwa [show (2*q+b)/2=q by omega, show (2*q+b)%2=b by omega] at h

def common : List (List Char) := [
  ['Z','Z','C','*','+','*','A','*','C','*'],
  ['B','C','*','Z','C','*','+','B','*','A','*','A','*','*','+'],
  ['Z','C','Z','+','B','C','*','*','+','*','*','+','B','Z','+','B','C','*','*','+','*','*','A','B','*','*','Z','C','*','+','B','*','A','C','*','*','*'],
  ['A','B','*','A','C','*','B','C','*','*','*','+'],
  ['Z','+','B','*','A','*','C','*','B','Z','C','*','+','*','A','C','*','*','*'],
  ['A','B','*','A','C','*','B','C','*','*','+','*','+']]
def oldWord := common ++ [
  ['Z','A','A','Z','*','+','Z','*','*','*','+','A','Z','A','A','Z','A','A','Z','*','+','Z','*','*','*','+','*','A','*','Z','*','*','*','+','*','*','A','C','*','*','A','Z','*','+','Z','C','*','+','*','*']]
def newWord := common ++ [
  ['Z','A','A','Z','*','+','Z','*','*','*','+','A','Z','A','A','C','*','Z','*','*','*','+','*','*','A','C','*','*','A','Z','*','+','Z','C','*','+','*','*']]
def textOf (xs : List (List Char)) : String :=
  String.ofList (xs.flatMap (fun row => row ++ ['\n']))
theorem old_exact : textOf oldWord = (include_str "reference147-word.txt") := by rfl
theorem new_exact : textOf newWord = (include_str "word.txt") := by rfl

theorem word_edit :
    oldWord.length = 7 ∧ newWord.length = 7 ∧ oldWord.take 6 = newWord.take 6 ∧
    (oldWord.drop 6).map List.length = [50] ∧
    (newWord.drop 6).map List.length = [38] ∧
    (oldWord.map List.length).sum = 156 ∧ (newWord.map List.length).sum = 144 ∧
    Gate42.wS.length = 38 ∧ Gate42.word.length = 144 := by decide +kernel

theorem startup_state :
    (Published.run Published.machine 431118 ⟨0,0,0,0⟩).q = 127 := by
  rw [Published.trace,Boot.startup]

#print axioms exact_reference
#print axioms counts
#print axioms changed_transition
#print axioms reduction
#print axioms old_exact
#print axioms new_exact
#print axioms word_edit
#print axioms startup_state
end Reduction146
