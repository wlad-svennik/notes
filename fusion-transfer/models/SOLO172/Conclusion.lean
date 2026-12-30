import Counters
import Equivalence
import Verify
namespace MeasuredMachine
open NFCS.Binary PointModel FusionSearch
noncomputable section
def runsForever : Prop := ¬ Halts compact ⟨0,0,0⟩
theorem numerical : runsForever ↔ ¬ Gate42.Generated 2 :=
  not_congr table_checked.2.2.2.2

/-- Exact equivalence with existence of the point-and-map algebra. -/
theorem machine_iff_model : runsForever ↔ Nonempty Upper.Realization :=
  numerical.trans PointModel.model_iff

theorem literal_iff : (¬ Published.Halts Published.machine) ↔ Nonempty Upper.Realization :=
  (not_congr literal_program).trans PointModel.model_iff

set_option maxRecDepth 32000 in
theorem verified172 :
    String.ofList (spelling compact) = (include_str "../source/machine.tm") ∧
    String.ofList (programRows.flatMap (fun l => l.map glyph ++ ['\n'])) =
      (include_str "../source/word.txt") ∧
    programRows.length = 12 ∧ programRows.flatten = Gate42.word ∧ Gate42.word.length = 292 ∧
    compact.fetch 44 0 = ⟨false, .left, 172⟩ ∧
    compact.states = 172 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ Gate42.Generated 2) ∧
    ((¬ Published.Halts Published.machine) ↔ Nonempty Upper.Realization) :=
  ⟨roundtrip,word_matches.2.2.2,word_matches.1,word_matches.2.1,word_matches.2.2.1,
    halt_instruction,count,valid,single_stop,all_accessible,table_checked.2.2.2.2,literal_iff⟩

/-- A concrete consequence of nonhalting in the quotient built from the rows.
    The class of tests consists of equality tests on two represented functions.
    This theorem asserts no existence of an external large cardinal. -/
theorem consequences (e : runsForever) :
    let n := numerical.mp e
    let A := model n
    A.off ∧ A.Tagged ∧
    (¬ A.Large (fun _ => False)) ∧
    (∀ t, A.Large (fun s => s ≠ t)) ∧
    (∀ P, test n P → A.Large P ∨ A.Large (fun s => ¬ P s)) ∧
    (∀ P, test n P → ∃ m k, ∀ s, A.S s → (P s ↔ A.r s k = A.r s m)) ∧
    (∀ v, A.S v → A.Large (fun s => le n v s ∧ v ≠ s)) ∧
    (∀ P, test n P → test n (fun t => ∃ y, P (A.code t y))) ∧
    (∀ P, test n P → ∃ f, rep n f ∧ ∀ x, (∃ y, P (A.code x y)) → P (A.code x (f x))) ∧
    (∀ P, test n P → (∃ v, P v) → ∃ u, P u ∧ ∀ v, P v → le n u v) := by
  let n := numerical.mp e
  exact ⟨off n,projection n,(model n).proper,(model n).nonprincipal,
    fun _ => decision n,fun _ => decode n,eventual n,fun _ => testExists n,fun _ => skolem n,fun _ => least n⟩
end
#print axioms numerical
#print axioms literal_iff
#print axioms verified172
#print axioms machine_iff_model
#print axioms consequences
end MeasuredMachine
