import Closed
import Classic
import RankBridge
import RankTransfer
import Enter141

namespace CountingMachine141
open NFCS.Binary

theorem literal_program : Published.Halts Published.machine ↔ Gate42.Generated 2 :=
  Published.literal.trans ((Wall.physical141 Wall.ready).trans
    (Micro.RankBridge.start_hit.trans RankPort.correct))

theorem table_checked :
    compact.states = 141 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ Gate42.Generated 2) :=
  ⟨NFCS.Binary.count, NFCS.Binary.valid, single_stop, all_accessible,
    same_halt.trans literal_program⟩

#print axioms literal_program
#print axioms table_checked
end CountingMachine141
