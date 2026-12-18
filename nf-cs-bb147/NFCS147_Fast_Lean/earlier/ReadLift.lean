import CascadeSelector
import NFCSMembershipCS
import CompactNF

/- A successful sample read on the tester's rows, with a separately
   prescribed value at the selector in the failed-sample case. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Classical FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFFn NFFn.NF188Finite Hin

namespace CompactCS
noncomputable section
variable {V : Type} [SetStructure V] [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]
local infixl:70 " ⬝ " => oldApp

/- For h = H x the selector sends h to K x. Applying this to any fixed c
   recovers x, and the same expression remains total on all other h.
   The singleton graph on the range of s raises the type of the output. -/
private def readD : SDef ![9,10,8,9,12] (fun _ _ v =>
    ∃ h y k x a z, Pr (v 0) h y ∧ AppR (v 1) h k ∧ AppR k (v 2) x ∧
      AppR (v 3) x a ∧ IsSing z a ∧ Rl (v 4) y z) :=
  SDef.ex (τ := ![9,10,8,9,12]) 9 (SDef.ex 9 (SDef.ex 9 (SDef.ex 8 (SDef.ex 8 (SDef.ex 9
    ((prD.comp ![6,5,4] 1).and
     ((appD.comp ![7,5,3] 1).and
      ((appD.comp ![3,8,2] 0).and
       ((appD.comp ![9,2,1] 0).and
        ((isSingD.comp ![0,1] 8).and (rlD.comp ![10,4,0] 9)))))))))))

private theorem readFromGraph (G s j c : V)
    (hg : ∀ y z, Rl G y z ↔ (∃ x, s ⬝ x = y) ∧ IsSing z y) :
    ∃ w : V, ∀ h, w ⬝ h = s ⬝ ((j ⬝ h) ⬝ c) := by
  obtain ⟨F,hF⟩ := readD.comprehension ![j,c,s,G]
  have graph (p : V) : p∈F ↔ ∃ h y, Pr p h y ∧ y = s ⬝ ((j ⬝ h) ⬝ c) := by
    apply (hF p).trans
    change (∃ h y k x a z, Pr p h y ∧ AppR j h k ∧ AppR k c x ∧
      AppR s x a ∧ IsSing z a ∧ Rl G y z) ↔ _
    constructor
    · rintro ⟨h,y,k,x,a,z,hp,hk,hx,ha,hz,hy⟩
      obtain rfl := (oldApp_iff _ _ _).mp hk
      obtain rfl := (oldApp_iff _ _ _).mp hx
      obtain rfl := (oldApp_iff _ _ _).mp ha
      exact ⟨h,y,hp,sing_inj ((hg _ _).mp hy).2 hz⟩
    · rintro ⟨h,y,hp,rfl⟩
      obtain ⟨z,hz⟩ := exists_sing (s ⬝ ((j ⬝ h) ⬝ c))
      exact ⟨h,_,_,_,_,z,hp,oldApp_spec _ _,oldApp_spec _ _,oldApp_spec _ _,hz,
        (hg _ _).mpr ⟨⟨_,rfl⟩,hz⟩⟩
  obtain ⟨w,hw⟩ := app_of_graph graph (fun h => ⟨_,rfl⟩) (fun _ _ _ f g => f.trans g.symm)
  exact ⟨w,fun h => (hw _ _).mp (oldApp_spec w h)⟩

private def patchD : SDef ![8,8,8] (fun _ _ v =>
    ∃ x y, Pr (v 0) x y ∧ ((x=v 1 ∧ y=v 2) ∨ (¬ x=v 1 ∧ y=v 1))) :=
  SDef.ex (τ:=![8,8,8]) 8 (SDef.ex 8 ((prD.comp ![2,1,0] 0).and
    (((SDef.eq 1 3).and (SDef.eq 0 4)).or ((SDef.eq 1 3).not.and (SDef.eq 0 3)))))

private theorem patchAt (j u : V) :
    ∃ w : V, w ⬝ j = u ∧ ∀ h, h ≠ j → w ⬝ h = j := by
  obtain ⟨F,hF⟩ := patchD.comprehension ![j,u]
  have graph (p : V) : p∈F ↔ ∃ h y, Pr p h y ∧ y = if h=j then u else j := by
    apply (hF p).trans
    change (∃ h y, Pr p h y ∧ ((h=j ∧ y=u) ∨ (¬h=j ∧ y=j))) ↔ _
    exact exists_congr fun h => exists_congr fun y => and_congr_right fun _ => by
      by_cases e : h=j <;> simp [e]
  obtain ⟨w,hw⟩ := app_of_graph graph (fun h => ⟨_,rfl⟩) (fun _ _ _ f g => f.trans g.symm)
  have out (h : V) := (hw _ _).mp (oldApp_spec w h)
  exact ⟨w,by rw [out,ite_eq_left rfl],fun h hne => by rw [out,ite_eq_right hne]⟩

private def rngD : SDef ![8,9] (fun _ _ v => ∃ x, AppR (v 1) x (v 0)) :=
  SDef.ex (τ := ![8,9]) 8 (appD.comp ![2,0,1] 0)

/- A pair in this graph has first coordinate {a} and second coordinate
   s (q (K a)). Both coordinates have type 9, while a has type 8. -/
private def raisedD : SDef ![11,9,10,10] (fun _ _ v =>
    ∃ a z k h b, a∈v 1 ∧ IsSing z a ∧ KR a k ∧ AppR (v 2) k h ∧
      AppR (v 3) h b ∧ IsOp (v 0) z b) :=
  SDef.ex (τ:=![11,9,10,10]) 8 (SDef.ex 9 (SDef.ex 9 (SDef.ex 9 (SDef.ex 9
    ((SDef.mem 4 6).and
     ((isSingD.comp ![3,4] 8).and
      ((kD.comp ![4,2] 0).and
       ((appD.comp ![7,2,1] 1).and
        ((appD.comp ![8,1,0] 1).and (isOpD.comp ![5,3,0] 9))))))))))

private theorem raised (D q s : V) : ∃ r : V, ∀ p, p∈r ↔
    ∃ a z, a∈D ∧ IsSing z a ∧ IsOp p z (s ⬝ (q ⬝ oldK a)) := by
  obtain ⟨r,hr⟩ := raisedD.comprehension ![D,q,s]
  refine ⟨r,fun p => (hr p).trans ?_⟩
  change (∃ a z k h b, a∈D ∧ IsSing z a ∧ KR a k ∧ AppR q k h ∧ AppR s h b ∧ IsOp p z b) ↔ _
  constructor
  · rintro ⟨a,z,k,h,b,ha,hz,hk,hh,hb,hp⟩
    obtain rfl := k_unique hk (oldK_spec a)
    obtain rfl := (oldApp_iff _ _ _).mp hh
    obtain rfl := (oldApp_iff _ _ _).mp hb
    exact ⟨a,z,ha,hz,hp⟩
  · rintro ⟨a,z,ha,hz,hp⟩
    exact ⟨a,z,_,_,_,ha,hz,oldK_spec _,oldApp_spec _ _,oldApp_spec _ _,hp⟩

open NFCS.Pure in
private theorem liftRead (cs : CS V) (q s j : V) (P : V → V)
    (pd : ∀ a, ∃ x, s ⬝ x = P a)
    (fixes : ∀ x, let R := fun a => s ⬝ (q ⬝ oldK a)
                  R (P (R (s ⬝ x))) = s ⬝ x) :
    ∃ w, ∀ h, w ⬝ h = s ⬝ ((j ⬝ h) ⬝ j) := by
  obtain ⟨D,h0⟩ := rngD.comprehension ![s]
  have hD (a : V) : a∈D ↔ ∃ x, s ⬝ x = a := (h0 a).trans (exists_congr (fun x => oldApp_iff s x a))
  let R := fun a => s ⬝ (q ⬝ oldK a)
  have rd (a : V) : R a ∈ D := (hD _).mpr ⟨_,rfl⟩
  have ident (a : V) (ha : a∈D) : R (P (R a)) = a := by
    obtain ⟨x,rfl⟩ := (hD _).mp ha
    exact fixes x
  have inj {a b : V} (ha : a∈D) (hb : b∈D) (eq : R a = R b) : a=b :=
    (ident _ ha).symm.trans ((congrArg (fun t => R (P t)) eq).trans (ident _ hb))
  obtain ⟨r,hr⟩ := raised D q s
  have edge (a b : V) : Edge r a b ↔ a∈D ∧ R a = b := by
    constructor
    · rintro ⟨z,hz,p,hp,hop⟩
      obtain ⟨a',z',hD',hz',hop'⟩ := (hr p).mp hp
      obtain ⟨rfl,e⟩ := op_inj hop' hop
      obtain rfl := sing_inj hz' hz
      exact ⟨hD',e⟩
    · rintro ⟨ha,rfl⟩
      obtain ⟨z,hz⟩ := exists_sing a
      obtain ⟨p,hp⟩ := exists_op z (R a)
      exact ⟨z,hz,p,(hr _).mpr ⟨a,z,ha,hz,hp⟩,hp⟩
  have dc : Cantorian D := by
    refine ⟨r,?_,?_,?_⟩
    · intro p hp
      obtain ⟨a,z,ha,hz,hp⟩ := (hr _).mp hp
      exact ⟨a,R a,z,ha,rd _,hz,hp⟩
    · intro a ha
      exact ⟨R a,⟨rd _,(edge _ _).mpr ⟨ha,rfl⟩⟩,fun b hb => ((edge _ _).mp hb.2).2.symm⟩
    · intro b hb
      have e := ident b hb
      have hP := (hD _).mpr (pd (R b))
      exact ⟨P (R b),⟨hP,(edge _ _).mpr ⟨hP,e⟩⟩,
        fun a ha => inj ha.1 hP (((edge _ _).mp ha.2).2.trans e.symm)⟩
  obtain ⟨G,hG⟩ := cs D dc
  exact readFromGraph G s j j (fun a z =>
    (rl_of_spec hG a z).trans (and_congr_left (fun _ => hD a)))

/-- Read the proposed witness at the marked point and at every tester row.
The same argument covers s = j. -/
theorem readSingleLaw (cs : NFCS.Pure.CS V) (a : Cascade.Algebra V)
    (ha : a.f = oldApp) (hk : a.k = oldK) (j : V) (sel : a.Select j) (hn : a.n = j)
    (s : V) : ∃ w,
      let d := a.f s (a.f w j)
      let R := fun t => a.f s (a.row t)
      let P := fun t => a.f s (a.f (a.f t s) j)
      ∀ x, a.f (a.f (a.row d) (R (P (R d)))) (a.f s x) = a.f w (a.row x) := by
  let R := fun t => a.f s (a.row t)
  let P := fun t => a.f s (a.f (a.f t s) j)
  by_cases good : ∀ u, R (P (R (a.f s u))) = a.f s u
  · have get : ∃ w, ∀ h, a.f w h = a.f s (a.f (a.f j h) j) := by
      have ran (t : V) : ∃ x, a.f s x = P t := ⟨_,rfl⟩
      unfold R Cascade.Algebra.row at good
      rw [ha,hk] at good
      rw [ha] at ran ⊢
      exact liftRead cs a.q s j P ran good
    obtain ⟨w,hw⟩ := get
    refine ⟨w,fun x => ?_⟩
    change a.f (a.f (a.row (a.f s (a.f w j))) (R (P (R (a.f s (a.f w j)))))) (a.f s x) = _
    rw [good,hw (a.row x),Cascade.Algebra.extract sel,a.ka]
    exact a.diag _ _
  · obtain ⟨u,miss⟩ := Classical.not_forall.mp good
    have get : ∃ w, a.f w j = u ∧ ∀ h, h ≠ j → a.f w h = j := by
      rw [ha]
      exact patchAt j u
    obtain ⟨w,wj,wh⟩ := get
    refine ⟨w,fun x => ?_⟩
    have ne : a.row x ≠ j := by
      intro eq
      exact Cascade.Algebra.never sel x (eq ▸ (a.special x).1)
    rw [wj,wh _ ne]
    exact (a.off _ _ (Ne.symm miss) _).trans hn
end
end CompactCS

#print axioms CompactCS.readSingleLaw
