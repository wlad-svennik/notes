import Realization150
import ZFUniverse
import FromMachine

/-!
FromMachine extracts a model of ordinary ZF directly from nonhalting.
In the converse direction, Realization150 constructs a point model in
Lean's hierarchy. Soundness of the numerical rules in that model excludes
any halting witness. The latter argument uses the ambient foundations.
It does not formalize the weak-base reduction via a model of V = L.
-/
namespace Fusion
open NFCS.Binary
open Universe Collapse

theorem table_elements (i : Nat) (x : V) :
    mem x (val (K i)) ↔ ∃ y, InF y (stage i).fam ∧ x = val y := by
  rw [mem_val]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨_,⟨j,rfl⟩,rfl⟩
  · rintro ⟨y,⟨j,rfl⟩,rfl⟩
    exact ⟨j,rfl⟩

theorem reader_bound (i : Nat) (x : P) :
    mem (val (read (K i) x)) (val (K i)) := by
  have h : InF P.o (stage i).fam := by rw [family_eq];exact root_mem _ _
  exact (table_elements _ _).mpr ⟨_,table_range h i (stage i).book x,rfl⟩

theorem consistent_ZF : ¬ ZF150.Inconsistent := ZF150.no_refutation model

/-- The graph construction proves the backward implication. The forward
implication uses the large point model, independently of the collapse. -/
theorem halts_iff_refutation : Halts compact ⟨0,0,0⟩ ↔ ZF150.Inconsistent :=
  ⟨fun h => (runs_forever h).elim, Internal.refutation_halts⟩

theorem literal_iff : Published.Halts Published.machine ↔ ZF150.Proof .bot :=
  same_halt.symm.trans halts_iff_refutation

theorem small_model_iff : (¬ Halts compact ⟨0,0,0⟩) ↔
    ∃ X : Type, ∃ r : X → X → Prop, ZF150.Laws r := by
  refine ⟨Internal.from_nonhalt,?_⟩
  rintro ⟨_,_,m⟩ h
  exact ZF150.no_refutation m (halts_iff_refutation.mp h)

set_option maxRecDepth 32000 in
theorem verified150 :
    compact.states = 150 ∧ compact.rows.size = 300 ∧ validRows compact = true ∧
    haltEdges compact = 1 ∧ (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ Gate42.Generated 2) ∧
    ((¬ Halts compact ⟨0,0,0⟩) ↔ ∃ X : Type, Nonempty (Model X)) ∧
    ((¬ Halts compact ⟨0,0,0⟩) ↔ ∃ X : Type, ∃ r : X → X → Prop, ZF150.Laws r) ∧
    (Halts compact ⟨0,0,0⟩ ↔ ZF150.Proof .bot) ∧
    (∀ k, (run compact k ⟨0,0,0⟩).q ≠ 150) :=
  ⟨count,rfl,valid,single_stop,all_accessible,blank_iff,point_equivalence,small_model_iff,
    halts_iff_refutation,
    fun k h => runs_forever ⟨k,h⟩⟩

#print axioms table_elements
#print axioms reader_bound
#print axioms consistent_ZF
#print axioms halts_iff_refutation
#print axioms literal_iff
#print axioms small_model_iff
#print axioms verified150
#print verified150
end Fusion
