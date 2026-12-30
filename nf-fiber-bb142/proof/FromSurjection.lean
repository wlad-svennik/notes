import PackedGraph
import PackReader
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
open Classical FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFFn NFFn.NF188Finite Hin
namespace CompactCS
noncomputable section
variable {V : Type} [SetStructure V] [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]

theorem single (cs : SurjectionPrinciple V) (a : Cascade.Algebra V)
    (ha : a.f = oldApp) (hk : a.k = oldK) (j : V) (sel : a.Select j) (hn : a.n = j)
    (s : V) : ∃ w, Fiber.NewRead a.f a.row j s (a.f w j) w := by
  refine packReader a j sel hn ?_ s ?_
  · rw [ha]
    exact patchAt j
  · intro good
    unfold Cascade.Algebra.row at good
    rw [ha,hk] at good
    obtain ⟨G,hg⟩ := rangeGraph cs a.q s good
    rw [ha]
    exact packedGraph s j G hg

theorem constructs (cs : SurjectionPrinciple V) : Nonempty (Fiber.Packed V) := by
  obtain ⟨a,j,ha,hk,hn,sel⟩ := markedAlgebra (V:=V)
  refine ⟨⟨a.f,a.row,j,a.gen,Cascade.Algebra.fixed sel,Cascade.Algebra.distinct sel,
    ?_,a.action,a.diag,?_,single cs a ha hk j sel hn⟩⟩
  · intro x y
    rw [Cascade.Algebra.extract sel,a.ka]
  · obtain ⟨w,hw⟩ := a.choice_w
    intro b c
    refine ⟨w b c,fun u => ?_⟩
    by_cases eq : b=c
    · subst c
      exact (a.diag _ _).trans (a.diag _ _).symm
    · have neq := mt (hw b c) eq
      exact (a.off _ _ (Ne.symm neq) _).trans (a.off _ _ (Ne.symm eq) _).symm
end
end CompactCS
#print axioms CompactCS.constructs
