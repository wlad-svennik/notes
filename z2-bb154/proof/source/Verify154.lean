import Relay154
import Literal154
import Standard154
import Conventional154

namespace Z154
open NFCS.Binary
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

/-- The single halt edge reads 0 in state 44, writes 0 and moves left. -/
theorem halt_instruction : compact.fetch 44 0 = ⟨false, .left, 154⟩ := rfl

/-- Statement including the exact input text and a finite Boolean certificate. -/
theorem end_to_end :
    String.ofList (spelling compact) = (include_str "machine.tm") ∧
    compact.rows.size = 308 ∧ compact.states = 154 ∧
    validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    ((∃ t, (run compact t ⟨0,0,0⟩).q = 154) ↔
     ∃ d : List Second.Instance, Second.check d = true) :=
  ⟨roundtrip,rfl,checked_machine.1,checked_machine.2.1,checked_machine.2.2.1,
    checked_machine.2.2.2.1,halts_iff_certificate⟩

open Gate42 in
def rows154 := [wJ,wD,wL,wB,wG,wF,wK,wH,wM,wP]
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
    rows154.length = 10 ∧ rows154.flatten = Gate42.word ∧ Gate42.word.length = 176 ∧
    String.ofList (rows154.flatMap (fun l => l.map glyph ++ ['\n'])) = (include_str "word.txt") :=
  ⟨rfl,rfl,Gate42.len,rfl⟩

#print axioms halt_instruction
#print axioms shared_153
#print axioms word_matches
#print axioms roundtrip
#print axioms table_checked
#print axioms halts_of_refutation
#print axioms refutation_of_halts
#print axioms checked_machine
#print axioms halts_iff_certificate
#print axioms nonhalting_iff_model
#print axioms nonhalting_iff_extensional
#print axioms end_to_end
#print axioms never_reaches_154
end Z154
