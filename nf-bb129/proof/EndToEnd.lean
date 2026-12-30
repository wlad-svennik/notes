import Serialize
import Numerical
import PureNF

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace PureMachine
open NFCS.Binary
noncomputable section

theorem blank_halts_iff_nf_refutes :
    Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  table_checked.2.2.2.2.trans CompactPure.calibration

theorem blank_nonhalting_iff_consistent :
    (¬ Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗡𝗙 :=
  (not_congr blank_halts_iff_nf_refutes).trans
    Entailment.consistent_iff_unprovable_bot.symm

theorem checked_machine :
    compact.states = 129 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙 ⊢ (⊥ : Sentence ℒₛₑₜ))) :=
  ⟨NFCS.Binary.count, NFCS.Binary.valid, single_stop, all_accessible,
    blank_halts_iff_nf_refutes⟩

/-- Byte-exact machine file, graph checks and both first-order equivalences. -/
theorem file129 :
    render compact = (include_str "machine.tm") ∧
    compact.states = 129 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙 ⊢ (⊥ : Sentence ℒₛₑₜ))) ∧
    ((¬ Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗡𝗙) :=
  ⟨render_exact,checked_machine.1,checked_machine.2.1,checked_machine.2.2.1,
    checked_machine.2.2.2.1,blank_halts_iff_nf_refutes,blank_nonhalting_iff_consistent⟩

#check blank_halts_iff_nf_refutes
#check blank_nonhalting_iff_consistent
#print axioms file129
#print axioms NFCS.Binary.render_exact
#print axioms Published.file_matches
#print axioms CompactPure.calibration
#print axioms blank_halts_iff_nf_refutes
#print axioms checked_machine
#print axioms blank_nonhalting_iff_consistent
end
end PureMachine
