import Transfer
import Tables

namespace FusionModel
open NFCS.Binary FusionSequents FusionSearch

/-- The ambient construction already supplies the witness required by
    'remaining'. The consistency premise is unnecessary in Lean. -/
theorem consistency_valuation : ¬ Zermelo.Inconsistent → HasValuation :=
  fun _ => has_valuation

theorem runs_forever : ¬ Halts compact ⟨0,0,0⟩ :=
  rows_nonhalt Tables.rows Tables.separated

/-- Semantic implication in Lean. No translation of derivations is used. -/
theorem halting_refutes (h : Halts compact ⟨0,0,0⟩) : Zermelo.Proof .bot :=
  (runs_forever h).elim

theorem halts_iff_refutation : Halts compact ⟨0,0,0⟩ ↔ Zermelo.Inconsistent :=
  ⟨halting_refutes,refutation_halts⟩

theorem literal_iff : Published.Halts Published.machine ↔ Zermelo.Proof .bot :=
  same_halt.symm.trans halts_iff_refutation

theorem popwip_iff_refutation : Proves [] (0,1) ↔ Zermelo.Proof .bot :=
  blank_popwip.symm.trans halts_iff_refutation

theorem small_model_iff : (¬ Halts compact ⟨0,0,0⟩) ↔
    ∃ X : Type, ∃ r : X → X → Prop, Zermelo.Laws r := by
  refine ⟨from_nonhalt,?_⟩
  rintro ⟨_,_,m⟩ h
  exact Zermelo.no_refutation m (halting_refutes h)

theorem consistent : ¬ Zermelo.Inconsistent := mt refutation_halts runs_forever

/- Check both input files, the exact machine size, the sequent semantics,
    the interpretation, the equivalence and every finite run. -/
set_option maxRecDepth 32000 in
theorem verified150 :
    String.ofList (spelling compact) = (include_str "../source/machine.tm") ∧
    String.ofList (programRows.flatMap (fun l => l.map glyph ++ ['\n'])) =
      (include_str "../source/word.txt") ∧
    programRows.length = 8 ∧ Gate42.word.length = 192 ∧
    compact.states = 150 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (Halts compact ⟨0,0,0⟩ ↔ Gate42.Generated 2) ∧
    (Halts compact ⟨0,0,0⟩ ↔ Proves [] (0,1)) ∧
    ((¬ Halts compact ⟨0,0,0⟩) ↔ ∃ X : Type, ∃ r : X → X → Prop, Zermelo.Laws r) ∧
    (Published.Halts Published.machine ↔ Zermelo.Proof .bot) ∧
    (∀ k, (run compact k ⟨0,0,0⟩).q ≠ 150) :=
  ⟨roundtrip,word_matches.2.2.2,word_matches.1,word_matches.2.2.1,
    count,valid,single_stop,table_checked.2.2.2.2,blank_popwip,small_model_iff,
    literal_iff,fun k h => runs_forever ⟨k,h⟩⟩

end FusionModel
#print axioms FusionModel.consistency_valuation
#print axioms FusionModel.runs_forever
#print axioms FusionModel.halting_refutes
#print axioms FusionModel.halts_iff_refutation
#print axioms FusionModel.literal_iff
#print axioms FusionModel.popwip_iff_refutation
#print axioms FusionModel.small_model_iff
#print axioms FusionModel.consistent
#print axioms FusionModel.verified150
#check FusionModel.halting_refutes
#check FusionModel.literal_iff
#check FusionModel.runs_forever
#check FusionModel.small_model_iff
#check FusionModel.verified150
