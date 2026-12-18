import AxLower
import Correspondence
import Ready133
import Classic

namespace CountingMachine
open NFCS.Binary

theorem literal_program : Published.Halts Published.machine ↔ Gate42.Generated 2 :=
  Published.literal.trans (Micro.packed133.trans Firn133.reaches)

theorem table_checked :
    compact.states = 138 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ Gate42.Generated 2) :=
  ⟨NFCS.Binary.count, NFCS.Binary.valid, single_stop, all_accessible,
    same_halt.trans literal_program⟩

theorem nohalt_quotient (h : ¬ Halts compact ⟨0,0,0⟩) :
    ∃ w : Rising145.Stage Loose.sig, (∀ a b, Rising.Split Loose.sig w.rel a b) ∧
      AxCode.Enhanced (w.cong.model w.laws) :=
  AxCode.lower (fun d => h (table_checked.2.2.2.2.mpr d))

#print axioms Published.file_matches
#print axioms literal_program
#print axioms table_checked
#print axioms nohalt_quotient
end CountingMachine
