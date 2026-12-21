import Gate42
import Correspondence
import Ready133
import Classic

namespace FusionSearch
open NFCS.Binary

theorem literal_program : Published.Halts Published.machine ↔ Gate42.Generated 2 :=
  Published.literal.trans (Micro.packed133.trans Firn133.reaches)

theorem table_checked :
    compact.states = @@STATES@@ ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ Gate42.Generated 2) :=
  ⟨NFCS.Binary.count, NFCS.Binary.valid, single_stop, all_accessible,
    same_halt.trans literal_program⟩

#print axioms Published.file_matches
#print axioms literal_program
#print axioms table_checked
end FusionSearch
