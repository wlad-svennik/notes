import AllCovered
import FiberModel
import Numerical
import WeakCalibration
import NFCSModelReadback
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory NFCS.Binary
namespace Fiber
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def InjectionModel : Prop :=
  ∃ (V : Type) (_ : Nonempty V) (_ : Tarski.Structure ℒλ V) (_ : Tarski.Structure.Eq ℒλ V)
      (_ : V↓[ℒλ] ⊧* 𝗙𝗡𝗙), ∀ X : V, FNF.Le X (FNF.simg X) → FNF.CountSet.Strong X

theorem injection_model (h : ¬Halts compact ⟨0,0,0⟩) : InjectionModel := by
    have no : ¬ Gate42.Generated 2 := fun p => h (CountingMachine.table_checked.2.2.2.2.mpr p)
    obtain ⟨w,z,H,j,g,extract,action,fix,gen,read⟩ := lower no
    let V := w.cong.Space
    let m := w.cong.model w.laws
    let e := w.cong.pass w.laws
    let S : NF188.Relabel.Basis V :=
      ⟨m.f,m.k,m.b,e.k,fun u v x => e.b x u v,fun h => Rising.extensional e h⟩
    let a := Rising.eye m
    let W := Rising.W m a (Rising.K m a)
    let J := Rising.T m a a
    have checks := w.cong.calibrated w.laws w.sep z
    let : ArbitraryBoolean.Basis V := NF196.Weak.weakBasis S W J checks.1 checks.2
    let : Nonempty V := ⟨J⟩
    let : Tarski.Structure ℒλ V := ArbitraryBoolean.fnStructure
    let : Tarski.Structure.Eq ℒλ V := ⟨fun _ _ => Iff.rfl⟩
    let : V↓[ℒλ] ⊧* 𝗙𝗡𝗙 := ArbitraryBoolean.fnModel_models
    have rep (x : V) : m.f (m.f (Rising.S m) m.j) (Rising.K m x) = H x := by
      apply Rising.extensional e
      intro y
      rw [e.b,e.k,action]
      rfl
    have diag (x y : V) : m.f (m.f (H x) x) y = y := by
      rw [action]
      exact e.diag _ _
    have same (x : V) : m.f (H x) x = J := by
      apply Rising.extensional e
      intro y
      exact (diag x y).trans (e.diag a y).symm
    have selected := FNF.selector_strong m.k H j (m.f m.b m.j) e.k rep diag read
    exact ⟨V,inferInstance,inferInstance,inferInstance,inferInstance,
      FNF.FiberShift.all_injecting m.k H j e.k extract same selected⟩

theorem consistent_cs (h : InjectionModel) : Entailment.Consistent 𝗡𝗙𝗔 := by
  obtain ⟨V,ne,s,e,hT,lift⟩ := h
  apply FNF.NFCSReadback.consistent_nfa_of_chartCS (M:=V)
  rintro X _ ⟨g,inj,_⟩
  exact lift X ⟨g,inj⟩

theorem nonhalting_implies_consistent_nfcs (h : ¬Halts compact ⟨0,0,0⟩) :
    Entailment.Consistent 𝗡𝗙𝗔 := consistent_cs (injection_model h)

theorem nfcs_refutation_implies_halt (h : 𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :
    Halts compact ⟨0,0,0⟩ :=
  Classical.byContradiction fun n =>
    Entailment.consistent_iff_unprovable_bot.mp (nonhalting_implies_consistent_nfcs n) h

#print axioms injection_model
#print axioms nonhalting_implies_consistent_nfcs
#print axioms nfcs_refutation_implies_halt
end Fiber
