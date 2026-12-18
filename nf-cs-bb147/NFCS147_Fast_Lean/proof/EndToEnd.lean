import BlankCS
import Mahlo
import Standard

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace NFCS
open Binary

/-- Both refutation predicates are attached to the same literal binary machine.
The initial configuration consists of state zero and two all-zero rays. -/
theorem compact_halts_iff_zfcm_refutes :
    Halts compact ⟨0,0,0⟩ ↔ (𝗭𝗙𝗖𝗠 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  same_halt.trans CompactCS.blank_halts_iff_zfcm_refutes

theorem compact_nonhalting_iff_consistent_zfcm :
    (¬ Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗭𝗙𝗖𝗠 :=
  (not_congr same_halt).trans CompactCS.blank_nonhalting_iff_consistent_zfcm

theorem checked_machine :
    compact.states = 147 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ))) ∧
    (Halts compact ⟨0,0,0⟩ ↔ (𝗭𝗙𝗖𝗠 ⊢ (⊥ : Sentence ℒₛₑₜ))) :=
  ⟨Binary.count, Binary.valid, single_stop, all_accessible,
    compact_halts_iff_nfcs_refutes, compact_halts_iff_zfcm_refutes⟩

#print axioms Published.file_matches
#print axioms BlankCS.literal
#print axioms compact_halts_iff_nfcs_refutes
#print axioms compact_nonhalting_iff_consistent_nfcs
#print axioms compact_nonhalting_iff_consistent_zfcm
#print axioms compact_halts_iff_zfcm_refutes
#print axioms checked_machine
end NFCS
