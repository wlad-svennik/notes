import EndToEnd
import FiberCover

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFCS.Binary
namespace Fiber
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

/-- The selected fiber and its singleton graph are sets in the same FunctionNF model. -/
def Interpreted : Prop :=
  ∃ (V : Type) (_ : Nonempty V) (_ : Tarski.Structure ℒλ V) (_ : Tarski.Structure.Eq ℒλ V)
      (_ : V↓[ℒλ] ⊧* 𝗙𝗡𝗙) (m : System V),
    m.f = FNF.App ∧ FNF.SelectedFiber m.H m.J ∧
    (∀ X : V, FNF.Covered m.H m.J X → FNF.CountSet.Strong X)

theorem interpretation : (¬Halts compact ⟨0,0,0⟩) ↔ Interpreted := by
  constructor
  · intro h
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
    have sep : j ≠ g := by
      intro eq
      have id (x : V) : m.f j x = x := by
        have a := gen j j x
        rw [← eq,fix,fix,extract] at a
        exact a.trans (e.k _ _)
      have collapse (x y : V) : m.f x y = y := by
        have v := diag x y
        have hx := extract x
        rw [id] at hx
        rw [hx,show m.f (m.k x) x = x from e.k _ _] at v
        exact v
      apply w.cong.nontrivial w.laws w.sep
      apply Rising.extensional e
      intro t
      rw [collapse,collapse]
    have k (x y : V) : m.f (m.f j (H x)) y = x := by
      rw [extract]
      exact e.k _ _
    let A : System V := ⟨m.f,H,j,g,fix,sep,k,gen,diag,fun b c => ⟨m.h c b,fun t => by
      rw [action,action]
      exact e.lens b c t⟩,read⟩
    have selected := FNF.selector_strong m.k H j (m.f m.b m.j) e.k rep diag read
    exact ⟨V,inferInstance,inferInstance,inferInstance,inferInstance,A,rfl,selected,
      fun _ c => FNF.of_covered selected c⟩
  · rintro ⟨V,_,_,_,_,m,_⟩
    exact nonhalting_iff_model.mpr ⟨V,⟨m⟩⟩
#print axioms interpretation
end Fiber
