import FromSurjection
import FiberModel
import Serialize
import Numerical
import WeakCalibration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace Fiber
open NFCS.Binary Gate42

/-- The model here is over an arbitrary small carrier, with no coding or
    computability requirements on its operations. -/
def HasModel : Prop := ∃ V : Type, Nonempty (System V)

theorem nonhalting_iff_model :
    (¬ Halts compact ⟨0,0,0⟩) ↔ HasModel := by
  rw [CountingMachine.table_checked.2.2.2.2]
  exact ⟨model,fun ⟨_,⟨m⟩⟩ => upper m⟩

theorem checked_machine :
    compact.states = 144 ∧ validRows compact = true ∧ haltEdges compact = 1 ∧
    (∀ q, q ≤ compact.states → Accessible compact q) ∧
    (Halts compact ⟨0,0,0⟩ ↔ ¬ HasModel) := by
  refine ⟨NFCS.Binary.count, NFCS.Binary.valid, single_stop, all_accessible, ?_⟩
  exact ⟨fun h e => nonhalting_iff_model.mpr e h,
    fun e => Classical.byContradiction fun h => e (nonhalting_iff_model.mp h)⟩

theorem consistent_nf (h : HasModel) : Entailment.Consistent 𝗡𝗙 := by
  have no : ¬Generated 2 := fun p =>
    nonhalting_iff_model.mpr h (CountingMachine.table_checked.2.2.2.2.mpr p)
  obtain ⟨w,z,_⟩ := lower no
  let V := w.cong.Space
  let m := w.cong.model w.laws
  let e := w.cong.pass w.laws
  let S : NF188.Relabel.Basis V :=
    ⟨m.f,m.k,m.b,e.k,fun u v x => e.b x u v,fun h => Rising.extensional e h⟩
  let a := Rising.eye m
  let W := Rising.W m a (Rising.K m a)
  let J := Rising.T m a a
  have checks := w.cong.calibrated w.laws w.sep z
  exact NF196.Weak.consistent S W J checks.1 checks.2

theorem nonhalting_implies_consistent_nf (h : ¬Halts compact ⟨0,0,0⟩) :
    Entailment.Consistent 𝗡𝗙 := consistent_nf (nonhalting_iff_model.mp h)

theorem nonhalting_of_surjection {V : Type} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗡𝗙] (h : CompactCS.SurjectionPrinciple V) :
    ¬Halts compact ⟨0,0,0⟩ :=
  nonhalting_iff_model.mpr ⟨V,CompactCS.constructs h⟩

#print axioms nonhalting_of_surjection
#print axioms Published.file_matches
#print axioms NFCS.Binary.render_exact
#print axioms checked_machine
#print axioms nonhalting_iff_model
#print axioms nonhalting_implies_consistent_nf
end Fiber
