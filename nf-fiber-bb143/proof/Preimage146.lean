import InjectionRule146
import Surjection

/-! The injection principle implies the surjection principle in the same NF model.
Pull a subset back along a surjection from TD to D, then take one singleton.
This defines an injection P(D) → T(P(D)). -/
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Hin NFCS.Pure
namespace CompactCS
set_option autoImplicit false
set_option maxHeartbeats 4000000

private def edgeD : SDef ![12,8,9] (fun _ _ v => Edge (v 0) (v 1) (v 2)) :=
  SDef.ex 9 ((isSingD.comp ![0,2] 8).and (rlD.comp ![1,0,3] 9))

private def pullD : SDef ![8,9,12,10] (fun _ _ v =>
    v 0 ∈ v 1 ∧ ∃ b, b ∈ v 3 ∧ Edge (v 2) (v 0) b) :=
  (SDef.mem 0 1).and (SDef.ex 9 ((SDef.mem 0 4).and (edgeD.comp ![3,1,0] 0)))

private def pullGraphD : SDef ![12,9,12] (fun _ _ v =>
    ∃ U s W, IsOp (v 0) U s ∧ IsSing s W ∧
    ∀ a, a ∈ W ↔ a ∈ v 1 ∧ ∃ b, b ∈ U ∧ Edge (v 2) a b) :=
  SDef.ex 10 (SDef.ex 10 (SDef.ex 9
    ((isOpD.comp ![3,2,1] 10).and ((isSingD.comp ![1,0] 9).and
      (SDef.all 8 ((SDef.mem 0 1).iff (pullD.comp ![0,5,6,3] 0)))))))

private def descendD : SDef ![10,9,12] (fun _ _ v =>
    ∃ a z u w, IsOp (v 0) a z ∧ a ∈ v 1 ∧ IsSing u a ∧ IsSing w z ∧ Rl (v 2) u w) :=
  SDef.ex 8 (SDef.ex 8 (SDef.ex 9 (SDef.ex 9
    ((isOpD.comp ![4,3,2] 8).and ((SDef.mem 3 5).and ((isSingD.comp ![1,3] 8).and
      ((isSingD.comp ![0,2] 8).and (rlD.comp ![6,1,0] 9))))))))

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]

private theorem pull_graph (D r : V) :
    ∃ f, ∀ U W, JensenNFU.SingRel (fun x y : V => x ∈ y) f U W ↔
      ∀ a, a ∈ W ↔ a ∈ D ∧ ∃ b, b ∈ U ∧ Edge r a b := by
  obtain ⟨f,hf⟩ := pullGraphD.comprehension ![D,r]
  change ∀ p, p ∈ f ↔ ∃ U s W, IsOp p U s ∧ IsSing s W ∧
    ∀ a, a ∈ W ↔ a ∈ D ∧ ∃ b, b ∈ U ∧ Edge r a b at hf
  refine ⟨f, fun U W => ⟨?_,?_⟩⟩
  · rintro ⟨s,hs,p,hp,h⟩
    obtain ⟨U',s',W',hp',hs',hw⟩ := (hf p).mp h
    obtain ⟨rfl,rfl⟩ := op_inj hp' hp
    obtain rfl := sing_inj hs' hs
    exact hw
  · intro hw
    obtain ⟨s,hs⟩ := exists_sing W
    obtain ⟨p,hp⟩ := exists_op U s
    exact ⟨s,hs,p,hp,(hf p).mpr ⟨U,s,W,hp,hs,hw⟩⟩

theorem surjection_of_injection
    (inj : JensenNFU.InjectionSets (fun x y : V => x ∈ y)) : SurjectionPrinciple V := by
  rintro D ⟨r,_,funR,onto⟩
  obtain ⟨P,hP⟩ := (SDef.all (τ:=![9,9]) 8 ((SDef.mem 0 1).imp (SDef.mem 0 2))).comprehension ![D]
  change ∀ U : V, U ∈ P ↔ ∀ b, b ∈ U → b ∈ D at hP
  obtain ⟨f,hf⟩ := pull_graph D r
  have st : JensenNFU.IsStronglyCantorian (fun x y : V => x ∈ y) P := by
    refine inj P ⟨f,?_,?_⟩
    · intro U _
      obtain ⟨W,hw⟩ := pullD.comprehension ![D,r,U]
      exact ⟨W,(hP W).mpr (fun b hb => ((hw b).mp hb).1),(hf U W).mpr hw⟩
    · intro U hU U' hU' W _ W' _ hw hw'
      have e := (hf U W).mp hw
      have e' := (hf U' W').mp hw'
      constructor
      · rintro rfl
        exact nf_ext fun a => (e a).trans (e' a).symm
      rintro rfl
      apply nf_ext
      intro b
      constructor
      · intro hb
        have hd := (hP U).mp hU b hb
        obtain ⟨a,ha,hab⟩ := onto b hd
        obtain ⟨_,c,hc,hac⟩ := (e' a).mp ((e a).mpr ⟨ha,b,hb,hab⟩)
        exact (funR a ha).unique (y₁:=c) (y₂:=b) ⟨(hP U').mp hU' c hc,hac⟩ ⟨hd,hab⟩ ▸ hc
      · intro hb
        have hd := (hP U').mp hU' b hb
        obtain ⟨a,ha,hab⟩ := onto b hd
        obtain ⟨_,c,hc,hac⟩ := (e a).mp ((e' a).mpr ⟨ha,b,hb,hab⟩)
        exact (funR a ha).unique (y₁:=c) (y₂:=b) ⟨(hP U).mp hU c hc,hac⟩ ⟨hd,hab⟩ ▸ hc
  obtain ⟨G,hG⟩ := st
  obtain ⟨K,hK⟩ := descendD.comprehension ![D,G]
  refine ⟨K,fun p => (hK p).trans ?_⟩
  change (∃ a z u w, IsOp p a z ∧ a ∈ D ∧ IsSing u a ∧ IsSing w z ∧ Rl G u w) ↔ _
  constructor
  · rintro ⟨a,z,u,w,hp,ha,hu,hw,q,hq,hop⟩
    obtain ⟨u',_,w',hs,hq'⟩ := (hG q).mp hq
    obtain ⟨rfl,rfl⟩ := op_inj hop hq'
    obtain rfl := sing_inj hw hs
    exact ⟨a,z,hp,ha,hu⟩
  · rintro ⟨a,z,hp,ha,hz⟩
    obtain ⟨w,hw⟩ := exists_sing z
    obtain ⟨q,hq⟩ := exists_op z w
    have hzP := (hP z).mpr fun b hb => (hz b).mp hb ▸ ha
    exact ⟨a,z,z,w,hp,ha,hz,hw,q,(hG q).mpr ⟨z,hzP,w,hw,hq⟩,hq⟩

#print axioms surjection_of_injection
end CompactCS
