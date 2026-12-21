import Numerical
namespace FusionSearch
open NFCS.Binary

def digit (i : Nat) := Char.ofNat (48 + i)
def decimal3 (n : Nat) : List Char :=
  (if n ≥ 100 then [digit (n / 100)] else []) ++
  (if n ≥ 10 then [digit ((n / 10) % 10)] else []) ++ [digit (n % 10)]

def printRow (t : Table) (j : Nat) : List Char :=
  let i := t.fetch (j / 2) (j % 2)
  decimal3 (j / 2) ++ [' ',digit (j % 2),' ',digit i.write.toNat,' ',
    (if i.move = .left then 'L' else 'R'),' '] ++ decimal3 i.next ++ ['\n']

def spelling (t : Table) : List Char :=
  (List.range t.rows.size).flatMap (printRow t)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
theorem roundtrip : String.ofList (spelling compact) = (include_str "machine.tm") := by
  rfl

#print axioms roundtrip
set_option maxRecDepth 32000 in
theorem halt_instruction : compact.fetch 44 0 = ⟨false, .left, @@STATES@@⟩ := rfl
open Gate42 in
def programRows := [wRow1,wRow2,wRow3,wRow4,wRow5,wRow6,wLast,wP]
def glyph : CountUp.Letter → Char
 | .a => 'A'
 | .b => 'B'
 | .c => 'C'
 | .z => 'Z'
 | .s => '*'
 | .i => '+'
 | .f => 'F'

set_option maxRecDepth 8000 in
theorem word_matches :
    programRows.length = 8 ∧ programRows.flatten = Gate42.word ∧ Gate42.word.length = @@SYMBOLS@@ ∧
    String.ofList (programRows.flatMap (fun l => l.map glyph ++ ['\n'])) = (include_str "word.txt") :=
  ⟨rfl,rfl,Gate42.len,rfl⟩

#print axioms halt_instruction
#print axioms word_matches
#print axioms table_checked

/-- Unified statement for the two literal input files. -/
theorem verified :
    String.ofList (spelling compact) = (include_str "machine.tm") ∧
    String.ofList (programRows.flatMap (fun l => l.map glyph ++ ['\n'])) = (include_str "word.txt") ∧
    programRows.length = 8 ∧ programRows.flatten = Gate42.word ∧ Gate42.word.length = @@SYMBOLS@@ ∧
    compact.fetch 44 0 = ⟨false, .left, @@STATES@@⟩ ∧
    compact.states = @@STATES@@ ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ Gate42.Generated 2) :=
  ⟨roundtrip, word_matches.2.2.2, word_matches.1, word_matches.2.1,
   word_matches.2.2.1, halt_instruction, table_checked⟩

#print axioms verified
#check table_checked
end FusionSearch
