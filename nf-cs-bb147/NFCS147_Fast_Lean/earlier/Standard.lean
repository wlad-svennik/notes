import Classic
import FullH

/- The same table and halting convention as in the previous NF+CS release. -/
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace NFCS
open Binary

theorem compact_halts_iff_nfcs_refutes :
    Halts compact ⟨0,0,0⟩ ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  same_halt.trans CompactCS.blank_halts_iff_nfcs_refutes

theorem compact_nonhalting_iff_consistent_nfcs :
    (¬ Halts compact ⟨0,0,0⟩) ↔ Entailment.Consistent 𝗡𝗙𝗔 :=
  (not_congr compact_halts_iff_nfcs_refutes).trans Entailment.consistent_iff_unprovable_bot.symm

#print axioms compact_halts_iff_nfcs_refutes
#print axioms compact_nonhalting_iff_consistent_nfcs
end NFCS
