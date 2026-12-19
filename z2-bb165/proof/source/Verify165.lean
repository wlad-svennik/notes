import Literal165
import Standard165
import Conventional165

namespace Z165
open NFCS.Binary
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

/-- Statement including the exact input text and a finite Boolean certificate. -/
theorem end_to_end :
    String.ofList (spelling compact) = (include_str "machine.tm") ∧
    compact.rows.size = 330 ∧ compact.states = 165 ∧
    validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    ((∃ t, (run compact t ⟨0,0,0⟩).q = 165) ↔
     ∃ d : List Second.Instance, Second.check d = true) :=
  ⟨roundtrip,rfl,checked_machine.1,checked_machine.2.1,checked_machine.2.2.1,
    checked_machine.2.2.2.1,halts_iff_certificate⟩

open Gate42 in
def rows165 := [wL,wA,wC,wB,wM,wJ,wK,wF,wH,wD,wG,wP]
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
    rows165.length = 12 ∧ rows165.flatten = Gate42.word ∧ Gate42.word.length = 204 ∧
    String.ofList (rows165.flatMap (fun l => l.map glyph ++ ['\n'])) = (include_str "word.txt") :=
  ⟨rfl,rfl,Gate42.len,rfl⟩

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
#print axioms never_reaches_165
end Z165
