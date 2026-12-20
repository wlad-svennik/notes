import Literal160

namespace Z160
open NFCS.Binary
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000


theorem machine_to_rules :
    String.ofList (spelling compact) = (include_str "machine.tm") ∧
    compact.rows.size = 346 ∧ compact.states = 173 ∧
    validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    ((∃ t, (run compact t ⟨0,0,0⟩).q = 173) ↔ Gate42.Generated 2) :=
    ⟨roundtrip,rfl,table_checked⟩

open Gate42 in
def rows160 := [wA,wB,wC,wD,wE,wF,wG,wH,wI,wJ,wY,wP]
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
    rows160.length = 12 ∧ rows160.flatten = Gate42.word ∧ Gate42.word.length = 292 ∧
    String.ofList (rows160.flatMap (fun l => l.map glyph ++ ['\n'])) = (include_str "word.txt") :=
  ⟨rfl,rfl,Gate42.len,rfl⟩

#print axioms word_matches
#print axioms roundtrip
#print axioms table_checked
#print axioms machine_to_rules
end Z160
