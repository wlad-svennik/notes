import ReadSample
-- Adapted from RPRBlend, RPRCore and NFCSSelectorRead, NF+CS Lean release.
import NFCSSelectorRead
import LiftRealization
set_option autoImplicit false
open JensenNFU.TFm (scons)
namespace FFL.FirstOrder.FNF.CountSet.RPR
noncomputable section
variable {M : Type} [Tarski.Structure ℒλ M] [Tarski.Structure.Eq ℒλ M] [Nonempty M] [M↓[ℒλ] ⊧* 𝗙𝗡𝗙]
local instance (p : Prop) : Decidable p := Classical.propDecidable p
local infixl:70 " ⬝ " => App

def hBlendTest (e : Nat → M) := (Mem (e 3) (e 4) ∧ Mem (e 0) ((e 7 ⬝ ((e 5 ⬝ e 3) ⬝ e 6)) ⬝ e 1)) ∨ (¬Mem (e 3) (e 4) ∧ Mem (e 0) (e 9 ⬝ (((e 10 ⬝ e 3) ⬝ e 6) ⬝ e 8)))

def hBlendB : BT [0,1,2,3,4,4,2,3,1,2,4] (hBlendTest (M:=M)) := by
  apply BT.congr (((BT.mem 3 4 3 rfl rfl).and (BT.ex 3 (BT.ex 2 (BT.ex 2 (BT.ex 1 ((BT.app 9 7 3 3 rfl rfl rfl).and ((BT.app 3 10 2 2 rfl rfl rfl).and ((BT.app 11 2 1 2 rfl rfl rfl).and ((BT.app 1 5 0 1 rfl rfl rfl).and (BT.mem 4 0 0 rfl rfl)))))))))).or (((BT.mem 3 4 3 rfl rfl).not).and (BT.ex 3 (BT.ex 2 (BT.ex 1 (BT.ex 1 ((BT.app 14 7 3 3 rfl rfl rfl).and ((BT.app 3 10 2 2 rfl rfl rfl).and ((BT.app 2 12 1 1 rfl rfl rfl).and ((BT.app 13 1 0 1 rfl rfl rfl).and (BT.mem 4 0 0 rfl rfl)))))))))))
  intro e
  simp [hBlendTest, JensenNFU.TFm.scons]

/-- The two already represented maps supplied by SingletonCover.realizeUV
    can be combined into the single selector required by the RPR rule. -/
theorem exists_hblend (D u v q j : M) (K : M → M) (kLaw : ∀ a x, K a ⬝ x = a)
    (vconst : ∀ t x, (v ⬝ t) ⬝ x = (v ⬝ t) ⬝ q)
    (leftSet : ∀ t, IsSet ((v ⬝ t) ⬝ q)) (rightSet : ∀ t, IsSet (u ⬝ t)) :
    ∃ s, ∀ t, s ⬝ t = if Mem t D then K (v ⬝ ((v ⬝ t) ⬝ q)) else K (K (u ⬝ (((j ⬝ t) ⬝ q) ⬝ q))) := by
  classical
  let env := scons D (scons v (scons q (scons v (scons q (scons u (fun _ => j))))))
  obtain ⟨s,hs⟩ := curry4 (M:=M) hBlendB env
  refine ⟨s,fun t => fn_ext (M:=M) inferInstance (fun b => fn_ext (M:=M) inferInstance (fun c => fn_ext (M:=M) inferInstance (fun d => ?_)))⟩
  have h := hs t b c d
  change s ⬝ t ⬝ b ⬝ c ⬝ d = bool ((Mem t D ∧ Mem d ((v ⬝ ((v ⬝ t) ⬝ q)) ⬝ c)) ∨ (¬Mem t D ∧ Mem d (u ⬝ (((j ⬝ t) ⬝ q) ⬝ q)))) at h
  by_cases hit : Mem t D
  · rw [ite_eq_left hit,kLaw,h,vconst _ c]
    apply Eq.trans _ (characteristic_mem _ _ (leftSet _)).symm
    exact bool_congr (by simp [hit])
  · rw [ite_eq_right hit,kLaw,kLaw,h]
    apply Eq.trans _ (characteristic_mem _ _ (rightSet _)).symm
    exact bool_congr (by simp [hit])

end
end FFL.FirstOrder.FNF.CountSet.RPR
namespace RPRCore
universe u
variable {V : Type u} (op : V → V → V) (K : V → V)
local infixl:70 " ⬝ " => op
theorem lowerLiftH (H : V → V) (J s : V) (B : V → Prop) (p g : V → V)
    (kLaw : ∀ b x, K b ⬝ x = b)
    (gp : ∀ b, B b → g (p b) = b) (pg : ∀ b, B b → p (g b) = b)
    (pIn : ∀ b, B b → B (p b)) (gIn : ∀ b, B b → B (g b))
    (left : ∀ b, B b → s ⬝ b = k2 K (p (p b)))
    (right : ∀ b, B b → s ⬝ H (k2 K b) = k2 K (g b))
    (range : ∀ x, ∃ b, B b ∧ s ⬝ x = k2 K b)
    (witness : ∃ z w, ∀ x, readSample op H J s (s ⬝ z) = s ⬝ z → w ⬝ H x = s ⬝ x) :
    ∃ w, ∀ x, w ⬝ H x = s ⬝ x := by
  obtain ⟨z,w,hw⟩ := witness
  obtain ⟨b,hb,wb⟩ := range z
  have r (a : V) (ha : B a) : R op H s (k2 K a) = k2 K (g a) := right a ha
  have pp (a : V) (ha : B a) : s ⬝ (k2 K a ⬝ s ⬝ J) = k2 K (p (p a)) := by
    change s ⬝ (K (K a) ⬝ s ⬝ J) = _
    rw [kLaw,kLaw,left a ha]
  have sample : readSample op H J s (s ⬝ z) = s ⬝ z := by
    rw [wb]; unfold readSample
    rw [r b hb,pp (g b) (gIn b hb),pg b hb,r (p b) (pIn b hb),gp b hb]
  exact ⟨w,fun x => hw x sample⟩

end RPRCore
open JensenNFU.TFm (scons)
set_option autoImplicit false
namespace FFL.FirstOrder.FNF.CountSet.RPR
noncomputable section
variable {M : Type} [Tarski.Structure ℒλ M] [Tarski.Structure.Eq ℒλ M] [Nonempty M] [hM : M↓[ℒλ] ⊧* 𝗙𝗡𝗙]
local infixl:70 " ⬝ " => App
attribute [local instance] singletonBase graphAbstraction

private theorem ncSingH (K : M → M) (kLaw : ∀ a x, K a ⬝ x = a) (a v : M) : sing a ≠ K v := by
  classical
  intro h
  obtain ⟨z,n⟩ : ∃ z : M, z ≠ a := if e : TT = a then ⟨FF,fun he => tt_ne_ff hM (e.trans he.symm)⟩ else ⟨TT,e⟩
  have y := characteristic_mem (sing a) a isSet_sing
  have f := characteristic_mem (sing a) z isSet_sing
  rw [bool_true (mem_sing.mpr rfl),h,kLaw] at y
  rw [bool_false (fun hz => n (mem_sing.mp hz)),h,kLaw] at f
  exact tt_ne_ff hM (y.symm.trans f)

-- Take the first coordinate from the read at H t, and the singleton
-- of the second from the read at t. The quantified constant c has level
-- three, while t has level two. The three copies of q are parameters.
def readGraphTest (e : Nat → M) :=
  ∃ t c, (∀ y, c ⬝ y = t) ∧
    e 0 = kp (((e 1 ⬝ (e 2 ⬝ c)) ⬝ e 4) ⬝ e 5)
      (sing (((e 3 ⬝ t) ⬝ e 5) ⬝ e 6))

def readGraphB : BT [3,4,4,3,2,1,0] (readGraphTest (M:=M)) := by
  apply BT.congr (BT.ex 2 (BT.ex 3 ((BT.all 2 (BT.app 1 0 2 2 rfl rfl rfl)).and
    (BT.ex 3 (BT.ex 3 (BT.ex 2 (BT.ex 1 (BT.ex 2 (BT.ex 1 (BT.ex 0 (BT.ex 1
      ((BT.app 12 8 7 3 rfl rfl rfl).and
      ((BT.app 11 7 6 3 rfl rfl rfl).and
      ((BT.app 6 14 5 2 rfl rfl rfl).and
      ((BT.app 5 15 4 1 rfl rfl rfl).and
      ((BT.app 13 9 3 2 rfl rfl rfl).and
      ((BT.app 3 15 2 1 rfl rfl rfl).and
      ((BT.app 2 16 1 0 rfl rfl rfl).and
      ((singB.sub [0,1] 0).and (kpB.sub [10,4,0] 1))))))))))))))))))))
  intro e
  simp [readGraphTest, JensenNFU.TFm.scons,nth]

theorem strong_readH (s w L q D : M) (K : M → M) (kLaw : ∀ a x, K a ⬝ x = a)
    (H : M → M) (rep : ∀ x, L ⬝ K x = H x)
    (range : ∀ t, ∃ b, Mem b D ∧ s ⬝ t = K (K b))
    (onto : ∀ b, Mem b D → ∃ t, s ⬝ t = K (K b))
    (lift : ∀ t, w ⬝ H t = s ⬝ t) : Strong D := by
  obtain ⟨G,hG,h⟩ := (readGraphB (M:=M)).set (scons w (scons L (scons s (fun _ => q))))
  refine ⟨G,hG,fun z => (h z).trans ?_⟩
  change (∃ t c, (∀ y, c ⬝ y = t) ∧
    z = kp (((w ⬝ (L ⬝ c)) ⬝ q) ⬝ q) (sing (((s ⬝ t) ⬝ q) ⬝ q))) ↔ _
  constructor
  · rintro ⟨t,c,hc,rfl⟩
    have eqc : c = K t := fn_ext hM (fun y => (hc y).trans (kLaw t y).symm)
    obtain ⟨b,hb,eq⟩ := range t
    exact ⟨b,hb,by rw [eqc,rep,lift,eq,kLaw,kLaw]⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨t,eq⟩ := onto b hb
    exact ⟨t,K t,kLaw t,by rw [rep,lift,eq,kLaw,kLaw]⟩

theorem all_cantorian_of_readH (K : M → M) (kLaw : ∀ a x, K a ⬝ x = a)
    (H : M → M) (j : M) (extract : ∀ x, j ⬝ H x = K x)
    (test : ∀ x y, H x ⬝ y = TT → x=y) (L : M)
    (rep : ∀ x, L ⬝ K x = H x) (probe : M)
    (law : ∀ s : M, ∃ z w, ∀ x, RPRCore.readSample App H probe s (s ⬝ z) = s ⬝ z → w ⬝ H x = s ⬝ x) : AllCantorian (M:=M) := by
  classical
  rintro X _ ⟨f,inj,onto⟩
  have hf : SingleImage.Bij f X (simg X) := ⟨⟨inj.dom,inj.tot,inj.func,inj.inj⟩,onto⟩
  by_cases nonemptyX : ∃ a, Mem a X
  · obtain ⟨a,ha⟩ := nonemptyX
    obtain ⟨h₀,hh₀⟩ := SingleImage.lift_bij hf
    obtain ⟨h,hh⟩ := SingleImage.lift_bij hh₀
    obtain ⟨p,g,shift⟩ := SingleImage.split_bij hh
    let D := simg (simg X)
    let d := sing (sing a)
    let q : M := TT
    have hd : Mem d D := mem_simg.mpr ⟨_,mem_simg.mpr ⟨a,ha,rfl⟩,rfl⟩
    have sets (x : M) (hx : Mem x D) : IsSet x := by
      obtain ⟨z,_,rfl⟩ := mem_simg.mp hx; exact isSet_sing
    obtain ⟨u,v,hu,hv⟩ := SingleImage.realizeUV q D d h p g shift hd sets
    change ∀ t : M, u ⬝ t = g (SingleImage.retract D d (t ⬝ q)) at hu
    change ∀ t y : M, (v ⬝ t) ⬝ y = p (SingleImage.retract D d t) at hv
    have sV (t : M) : IsSet ((v ⬝ t) ⬝ q) := by rw [hv]; exact sets _ (shift.k_mem _ (SingleImage.retract_in hd t))
    have sU (t : M) : IsSet (u ⬝ t) := by rw [hu]; exact sets _ (shift.l_mem _ (SingleImage.retract_in hd _))
    obtain ⟨s,hs⟩ := exists_hblend D u v q j K kLaw (fun t x => (hv t x).trans (hv t q).symm) sV sU
    have hvK (t : M) : v ⬝ t = K (p (SingleImage.retract D d t)) := fn_ext hM (fun z => (hv t z).trans (kLaw _ z).symm)
    have leftClause (b : M) (hb : Mem b D) : s ⬝ b = K (K (p (p b))) := by
      have hp : Mem (p b) D := shift.k_mem _ hb
      rw [hs,ite_eq_left hb,hv,SingleImage.retract_fix hb,hvK,SingleImage.retract_fix hp]
    have R (b : M) (hb : Mem b D) : s ⬝ H (K (K b)) = K (K (g b)) := by
      have out : ¬ Mem (H (K (K b))) D := by
        intro hh
        obtain ⟨a',ha',hEq⟩ := mem_simg.mp hh
        obtain ⟨c',_,rfl⟩ := mem_simg.mp ha'
        have atSing : H (K (K b)) ⬝ sing c' = TT := by
          rw [hEq,characteristic_mem _ _ isSet_sing,bool_true (mem_sing.mpr rfl)]
        exact ncSingH K kLaw c' (K b) (test _ _ atSing).symm
      rw [hs,ite_eq_right out,extract,kLaw,kLaw,hu,kLaw,SingleImage.retract_fix hb]
    have range (t : M) : ∃ b, Mem b D ∧ s ⬝ t = K (K b) := by
      by_cases ht : Mem t D
      · exact ⟨p (p t),shift.k_mem _ (shift.k_mem _ ht),leftClause t ht⟩
      · rw [hs,ite_eq_right ht,hu]
        exact ⟨_,shift.l_mem _ (SingleImage.retract_in hd _),rfl⟩
    have all (b : M) (hb : Mem b D) : ∃ t, s ⬝ t = K (K b) := by
      have hgb := shift.l_mem _ hb
      refine ⟨g (g b),?_⟩
      rw [leftClause _ (shift.l_mem _ hgb),shift.kl _ hgb,shift.kl _ hb]
    obtain ⟨w,hw⟩ := RPRCore.lowerLiftH App K H probe s (fun x => Mem x D) p g kLaw shift.lk shift.kl shift.k_mem shift.l_mem leftClause R range (law s)
    exact SingleImage.strong_down (SingleImage.strong_down (strong_readH s w L q D K kLaw H rep range all hw))
  · exact ⟨emp,isSet_emp,fun z => ⟨fun bad => False.elim (not_mem_emp z bad),fun ⟨y,hy,_⟩ => False.elim (nonemptyX ⟨y,hy⟩)⟩⟩
end
end FFL.FirstOrder.FNF.CountSet.RPR
#print axioms FFL.FirstOrder.FNF.CountSet.RPR.all_cantorian_of_readH

