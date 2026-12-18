import Verified146

/-! The reverse of Preimage146. A graph of an injection need only behave
as a function on the indicated fields. The inverse is explicitly restricted
to those fields and completed by one default value. -/
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Hin NFCS.Pure
namespace CompactCS
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

private def Arrow {V : Type} [SetStructure V] (f b a : V) : Prop :=
  JensenNFU.SingRel (fun x y : V => x ∈ y) f b a

private def arrowD : SDef ![12,9,8] (fun _ _ v => Arrow (v 0) (v 1) (v 2)) :=
  SDef.ex 9 ((isSingD.comp ![0,3] 8).and
    (SDef.ex 11 ((isOpD.comp ![0,3,1] 9).and (SDef.mem 0 2))))

private def Back {V : Type} [SetStructure V] (X f d a b : V) : Prop :=
  b ∈ X ∧ (Arrow f b a ∨ ((¬ ∃ c, c ∈ X ∧ Arrow f c a) ∧ b = d))

private def backD : SDef ![10,12,9,8,9] (fun _ _ v =>
    Back (v 0) (v 1) (v 2) (v 3) (v 4)) :=
  (SDef.mem 4 0).and ((arrowD.comp ![1,4,3] 0).or
    ((SDef.ex 9 ((SDef.mem 0 1).and (arrowD.comp ![2,0,4] 0))).not.and (SDef.eq 4 2)))

private def reverseD : SDef ![11,9,10,12,9] (fun _ _ v =>
    ∃ a z b, IsOp (v 0) z b ∧ a ∈ v 1 ∧ IsSing z a ∧ Back (v 2) (v 3) (v 4) a b) :=
  SDef.ex 8 (SDef.ex 9 (SDef.ex 9 ((isOpD.comp ![3,1,0] 9).and
    ((SDef.mem 2 4).and ((isSingD.comp ![1,2] 8).and (backD.comp ![5,6,7,2,0] 0))))))

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]

theorem injection_of_surjection (sur : SurjectionPrinciple V) :
    JensenNFU.InjectionSets (fun x y : V => x ∈ y) := by
  rintro X ⟨f,tot,inj⟩
  by_cases hne : ∃ d, d ∈ X
  · obtain ⟨d,hd⟩ := hne
    obtain ⟨r,hr⟩ := reverseD.comprehension ![X,X,f,d]
    change ∀ p, p ∈ r ↔ ∃ a z b, IsOp p z b ∧ a ∈ X ∧ IsSing z a ∧ Back X f d a b at hr
    have edge (a b : V) : Edge r a b ↔ a ∈ X ∧ Back X f d a b := by
      constructor
      · rintro ⟨z,hz,p,hp,hop⟩
        obtain ⟨a',z',b',hop',ha',hz',h⟩ := (hr p).mp hp
        obtain ⟨rfl,rfl⟩ := op_inj hop hop'
        obtain rfl := sing_inj hz hz'
        exact ⟨ha',h⟩
      · rintro ⟨ha,h⟩
        obtain ⟨z,hz⟩ := exists_sing a
        obtain ⟨p,hp⟩ := exists_op z b
        exact ⟨z,hz,p,(hr p).mpr ⟨a,z,b,hp,ha,hz,h⟩,hp⟩
    have E (b a : V) (hb : b ∈ X) (ha : a ∈ X) (h : Arrow f b a) :
        Edge r a b := (edge _ _).mpr ⟨ha,hb,Or.inl h⟩
    have total (a : V) (ha : a ∈ X) : ∃! b, b ∈ X ∧ Edge r a b := by
      by_cases e : ∃ b, b ∈ X ∧ Arrow f b a
      · obtain ⟨b,hb,h⟩ := e
        refine ⟨b,⟨hb,E b a hb ha h⟩,?_⟩
        rintro c ⟨hc,hc'⟩
        rcases ((edge a c).mp hc').2.2 with p | p
        · exact (inj c hc b hb a ha a ha p h).mpr rfl
        · exact (p.1 ⟨b,hb,h⟩).elim
      · refine ⟨d,⟨hd,(edge _ _).mpr ⟨ha,hd,Or.inr ⟨e,rfl⟩⟩⟩,?_⟩
        rintro c ⟨hc,hc'⟩
        rcases ((edge a c).mp hc').2.2 with p | p
        · exact (e ⟨c,hc,p⟩).elim
        · exact p.2
    have onto (b : V) (hb : b ∈ X) : ∃ a, a ∈ X ∧ Edge r a b := by
      obtain ⟨a,ha,h⟩ := tot b hb
      exact ⟨a,ha,E b a hb ha h⟩
    have edges (p : V) (hp : p ∈ r) :
        ∃ a b z, a∈X ∧ b∈X ∧ IsSing z a ∧ IsOp p z b := by
      obtain ⟨a,z,b,hop,ha,hz,h⟩ := (hr p).mp hp
      exact ⟨a,b,z,ha,h.1,hz,hop⟩
    obtain ⟨G,hG⟩ := sur X ⟨r,edges,total,onto⟩
    refine ⟨G,fun p => (hG p).trans ⟨?_,?_⟩⟩
    · rintro ⟨a,z,hp,ha,hz⟩
      exact ⟨a,ha,z,hz,hp⟩
    · rintro ⟨a,ha,z,hz,hp⟩
      exact ⟨a,z,hp,ha,hz⟩
  · refine ⟨X,fun p => ⟨fun h => (hne ⟨p,h⟩).elim,?_⟩⟩
    rintro ⟨a,ha,_⟩
    exact (hne ⟨a,ha⟩).elim

theorem one_sided_iff :
    JensenNFU.InjectionSets (fun x y : V => x ∈ y) ↔ SurjectionPrinciple V :=
  ⟨surjection_of_injection,injection_of_surjection⟩
#print axioms one_sided_iff
end CompactCS

namespace Fiber
theorem injection_model_iff_nfcs : InjectionNF ↔ Entailment.Consistent 𝗡𝗙𝗔 := by
  refine ⟨?_,injection_nf_of_consistent_nfcs⟩
  rintro ⟨V,s,ne,hNF,h⟩
  exact nonhalting_implies_consistent_nfcs
    (nonhalting_of_surjection (V:=V) (CompactCS.surjection_of_injection h))
#print axioms injection_model_iff_nfcs
end Fiber
