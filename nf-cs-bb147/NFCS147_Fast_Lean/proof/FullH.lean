import PureH
import DownRead
import Published
import NFCSCurrentEquivalence
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace CompactCS
open Classical
open NFFn NFFn.NF188Finite DirectTranslation
open JensenNFU.TFm (scons scons_zero scons_succ)
noncomputable section

theorem consistent (h : ¬Gate42.Generated 2) : Entailment.Consistent 𝗡𝗙𝗔 := by
  obtain ⟨w,z,H,j,extract,action,read⟩ := DiagonalCS.lower h
  let V := w.cong.Space
  let m := w.cong.model w.laws
  let e := w.cong.pass w.laws
  let S : NF188.Relabel.Basis V :=
    ⟨m.f,m.k,m.b,e.k,fun u v x => e.b x u v,fun h => Rising.extensional e h⟩
  let a := Rising.eye m
  let W := Rising.W m a (Rising.K m a)
  let J := Rising.T m a a
  have checks := w.cong.calibrated w.laws w.sep z
  letI : ArbitraryBoolean.Basis V := NF196.Weak.weakBasis S W J checks.1 checks.2
  letI : Nonempty V := ⟨J⟩
  letI : Tarski.Structure ℒλ V := ArbitraryBoolean.fnStructure
  letI : Tarski.Structure.Eq ℒλ V := ⟨fun _ _ => Iff.rfl⟩
  letI : V↓[ℒλ] ⊧* 𝗙𝗡𝗙 := ArbitraryBoolean.fnModel_models
  have test (x y : V) (he : m.f (H x) y = J) : x = y := by
    rw [action] at he
    change Rising.T m y x = Rising.T m a a at he
    by_contra ne
    have f := ((w.cong.split w.laws z) y x).resolve_left (Ne.symm ne)
    have ee : m.f (Rising.T m y x) a = m.f (Rising.T m y x) (Rising.K m a) := f _ _
    rw [he,e.diag,e.diag] at ee
    exact w.cong.nontrivial w.laws w.sep ee
  have rep (x : V) : m.f (m.f (Rising.S m) m.j) (Rising.K m x) = H x := by
    apply Rising.extensional e
    intro y
    rw [e.b,e.k,action]
    rfl
  exact FNF.NFCSReadback.consistent_nfa_of_chartCS
    (FNF.CountSet.RPR.all_cantorian_of_readH m.k e.k H j extract test (m.f m.b m.j) rep j read)

theorem calibration : Gate42.Generated 2 ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  ⟨refute,fun h => Classical.byContradiction fun hn => Entailment.consistent_iff_unprovable_bot.mp (consistent hn) h⟩
theorem blank_halts_iff_nfcs_refutes : Published.Halts Published.machine ↔ (𝗡𝗙𝗔 ⊢ (⊥ : Sentence ℒₛₑₜ)) :=
  Published.literal.trans ((Micro.packed133.trans Firn133.reaches).trans calibration)

#print axioms calibration
#print axioms blank_halts_iff_nfcs_refutes
end
end CompactCS
