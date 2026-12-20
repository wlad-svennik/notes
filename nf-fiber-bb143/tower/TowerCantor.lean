import TowerFix
import HostDD
import HostCantor
import HostSeq

set_option autoImplicit false

/-!
# The tower side of the clauses for the Axiom of Cantorian Sets

* `exists_canEn`, `canEn_unique`, `canEn_bij`: every set of the host has a canonical enumeration
  (`Host.CanEn` of `HostTerm.lean`), and two sets that map one-to-one onto each other have the
  same index set.
* `suppP_iff`: the two forms of "the automorphisms that fix a set of tokens pointwise fix an
  object of a lower level", through a derivative along a set of levels and through the iterated
  derivative along a chain.
* `IsSup`, `LSup`, `IsMov`, `LMov`, `PathLev`: the least support of an object, the least member
  of a set that the least support of the set does not support, and the levels on the paths of
  its least support.
* **`rigid_all`**: under the hypotheses of `rigid_sing`, if the marker level is not a level on
  those paths, then the least support of the set supports every member of the set.
-/

namespace Host

variable {H : Host}

theorem def_bij : Def3 H (fun e J Y => H.Bij e J Y) := by
  unfold Bij
  hdef

theorem bij_idOn (Y : H.W) : H.Bij (H.idOn Y) Y Y := by
  refine ⟨⟨fun p hp => ?_, fun a b b' h h' => ?_⟩, fun j => ⟨fun h => ⟨j, app_idOn.mpr ⟨h, rfl⟩⟩,
    fun ⟨x, h⟩ => (app_idOn.mp h).1⟩, fun x => ⟨fun h => ⟨x, app_idOn.mpr ⟨h, rfl⟩⟩, ?_⟩,
    fun j j' x h h' => ?_⟩
  · obtain ⟨-, v, e⟩ := H.mem_sepS.mp hp
    exact ⟨v, v, H.isOp_iff.mpr e⟩
  · rw [(app_idOn.mp h).2, (app_idOn.mp h').2]
  · rintro ⟨j, h⟩
    obtain ⟨hj, e⟩ := app_idOn.mp h
    rw [e]
    exact hj
  · rw [← (app_idOn.mp h).2, ← (app_idOn.mp h').2]

theorem bij_comp {e g J Y Y' : H.W} (he : H.Bij e J Y) (hg : H.Bij g Y Y') :
    H.Bij (H.comp g e) J Y' := by
  obtain ⟨⟨-, ef⟩, ed, er, ei⟩ := he
  obtain ⟨⟨-, gf⟩, gd, gr, gi⟩ := hg
  refine ⟨⟨comp_pairs g e, fun a b b' h h' => ?_⟩, fun j => ?_, fun y => ?_, fun j j' y h h' => ?_⟩
  · obtain ⟨z, h1, h2⟩ := app_comp.mp h
    obtain ⟨z', h1', h2'⟩ := app_comp.mp h'
    rw [ef _ _ _ h1' h1] at h2'
    exact gf _ _ _ h2 h2'
  · constructor
    · intro hj
      obtain ⟨x, hx⟩ := (ed j).mp hj
      obtain ⟨y, hy⟩ := (gd x).mp ((er x).mpr ⟨j, hx⟩)
      exact ⟨y, app_comp.mpr ⟨x, hx, hy⟩⟩
    · rintro ⟨y, h⟩
      obtain ⟨x, hx, -⟩ := app_comp.mp h
      exact (ed j).mpr ⟨x, hx⟩
  · constructor
    · intro hy
      obtain ⟨x, hx⟩ := (gr y).mp hy
      obtain ⟨j, hj⟩ := (er x).mp ((gd x).mpr ⟨y, hx⟩)
      exact ⟨j, app_comp.mpr ⟨x, hj, hx⟩⟩
    · rintro ⟨j, h⟩
      obtain ⟨x, -, hx⟩ := app_comp.mp h
      exact (gr y).mpr ⟨x, hx⟩
  · obtain ⟨z, h1, h2⟩ := app_comp.mp h
    obtain ⟨z', h1', h2'⟩ := app_comp.mp h'
    rw [gi _ _ _ h2' h2] at h1'
    exact ei _ _ _ h1 h1'

theorem bij_inv {g Y Y' : H.W} (hg : H.Bij g Y Y') : H.Bij (H.inv g) Y' Y := by
  obtain ⟨⟨-, gf⟩, gd, gr, gi⟩ := hg
  exact ⟨⟨isFun_inv_pairs g, fun a b b' h h' => gi _ _ _ (app_inv.mp h) (app_inv.mp h')⟩,
    fun y => (gr y).trans ⟨fun ⟨x, h⟩ => ⟨x, app_inv.mpr h⟩, fun ⟨x, h⟩ => ⟨x, app_inv.mp h⟩⟩,
    fun x => (gd x).trans ⟨fun ⟨y, h⟩ => ⟨y, app_inv.mpr h⟩, fun ⟨y, h⟩ => ⟨y, app_inv.mp h⟩⟩,
    fun j j' x h h' => gf _ _ _ (app_inv.mp h) (app_inv.mp h')⟩

/-- **Every set has a canonical enumeration.** -/
theorem exists_canEn (Y : H.W) : ∃ J e, H.CanEn Y J e := by
  have hd := H.def_bij
  obtain ⟨J, ⟨e0, he0⟩, hJ⟩ := H.least' (fun J => ∃ e, H.Bij e J Y) (by hdef)
    (a := Y) ⟨_, H.bij_idOn Y⟩
  obtain ⟨e, he, hmin⟩ := H.least' (fun e => H.Bij e J Y) (by hdef) he0
  exact ⟨J, e, he, fun J' e' hlt hb => hJ J' hlt ⟨e', hb⟩, hmin⟩

theorem canEn_unique {Y J e J' e' : H.W} (h : H.CanEn Y J e) (h' : H.CanEn Y J' e') :
    J = J' ∧ e = e' := by
  have eJ : J = J' := by
    rcases H.lt_tri J J' with hl | hl | hl
    · exact (h'.2.1 J e hl h.1).elim
    · exact hl
    · exact (h.2.1 J' e' hl h'.1).elim
  subst eJ
  refine ⟨rfl, ?_⟩
  rcases H.lt_tri e e' with hl | hl | hl
  · exact (h'.2.2 e hl h.1).elim
  · exact hl
  · exact (h.2.2 e' hl h'.1).elim

/-- **Two sets that map one-to-one onto each other have the same index set.** -/
theorem canEn_bij {Y Y' J e J' e' g : H.W} (hg : H.Bij g Y Y') (h : H.CanEn Y J e)
    (h' : H.CanEn Y' J' e') : J = J' := by
  rcases H.lt_tri J J' with hl | hl | hl
  · exact (h'.2.1 J _ hl (bij_comp h.1 hg)).elim
  · exact hl
  · exact (h.2.1 J' _ hl (bij_comp h'.1 (bij_inv hg))).elim

/-- A set in the host witnessing an injection. The range may be proper. -/
def Embeds146 (H : Host) (X Y : H.W) : Prop :=
  ∃ g, H.IsFun g ∧ (∀ a, a ∈ X ↔ ∃ b, H.App g a b) ∧
    (∀ b, (∃ a, H.App g a b) → b ∈ Y) ∧
    ∀ a c b, H.App g a b → H.App g c b → a = c

theorem embeds_of_bij {g X Y : H.W} (h : H.Bij g X Y) : H.Embeds146 X Y :=
  ⟨g, h.1, h.2.1, fun b => (h.2.2.1 b).mpr, h.2.2.2⟩

theorem Embeds146.trans {X Y Z : H.W} (h : H.Embeds146 X Y) (k : H.Embeds146 Y Z) :
    H.Embeds146 X Z := by
  obtain ⟨f,hf,df,rf,jf⟩ := h
  obtain ⟨g,hg,dg,rg,jg⟩ := k
  refine ⟨H.comp g f, ⟨comp_pairs g f, ?_⟩, fun a => ⟨?_,?_⟩, ?_, ?_⟩
  · intro a c c' hc hc'
    obtain ⟨b,hb,hbc⟩ := app_comp.mp hc
    obtain ⟨b',hb',hbc'⟩ := app_comp.mp hc'
    obtain rfl := hf.2 _ _ _ hb hb'
    exact hg.2 _ _ _ hbc hbc'
  · intro ha
    obtain ⟨b,hb⟩ := (df a).mp ha
    obtain ⟨c,hc⟩ := (dg b).mp (rf b ⟨_,hb⟩)
    exact ⟨c, app_comp.mpr ⟨b,hb,hc⟩⟩
  · rintro ⟨c,hc⟩
    obtain ⟨b,hb,_⟩ := app_comp.mp hc
    exact (df a).mpr ⟨_,hb⟩
  · rintro c ⟨a,hc⟩
    obtain ⟨b,_,hb⟩ := app_comp.mp hc
    exact rg c ⟨_,hb⟩
  · intro a a' c hc hc'
    obtain ⟨b,hb,hbc⟩ := app_comp.mp hc
    obtain ⟨b',hb',hbc'⟩ := app_comp.mp hc'
    obtain rfl := jg _ _ _ hbc hbc'
    exact jf _ _ _ hb hb'

namespace Tower

variable (T : Tower H)

/-- The iterated derivatives along the chain without its first level. -/
theorem derN_shift (t : ℕ → H.W) (π : H.W) :
    ∀ i, T.derN (fun j => t (j + 1)) (T.derN t π 1) i = T.derN t π (i + 1)
  | 0 => rfl
  | i + 1 => by
    show H.derS T.M (T.derN (fun j => t (j + 1)) (T.derN t π 1) i) (t (i + 1)) (t (i + 1 + 1)) =
      H.derS T.M (T.derN t π (i + 1)) (t (i + 1)) (t (i + 1 + 1))
    rw [derN_shift t π i]

theorem chain_shift {t : ℕ → H.W} {k : ℕ} (hc : T.Chain t (k + 1)) :
    T.Chain (fun j => t (j + 1)) k :=
  ⟨T.chain_proper hc 1 (by omega), fun i hi => hc.desc (i + 1) (by omega)⟩

theorem chain_le {t : ℕ → H.W} {k k' : ℕ} (hc : T.Chain t k) (h : k' ≤ k) : T.Chain t k' :=
  ⟨hc.top, fun i hi => hc.desc i (by omega)⟩

/-- **The two forms of a support through a chain.** -/
theorem suppP_iff {t : ℕ → H.W} {k i : ℕ} {W x : H.W} (hc : T.Chain t k) (hi : i ≤ k) :
    T.SuppP (t 0) W (H.chainSet t i) (t i) x ↔ ∀ g, H.IsAut T.M T.d T.F (t 0) g →
      (∀ v, v ∈ W → H.App g v v) → H.ActRaw T.F (t i) (T.derN t g i) x x := by
  have key : ∀ g, H.IsAut T.M T.d T.F (t 0) g →
      H.IsDerP g (H.chainSet t i) (t i) (T.derN t g i) := fun g hg => by
    have h := T.derN_derP hc hg (isDerP_self hg) i hi
    rw [bun_emp'] at h
    exact h
  constructor
  · exact fun h g hg hfix => h g _ hg hfix (key g hg)
  · intro h g ρ hg hfix hρ
    rw [derP_unique hρ (key g hg)]
    exact h g hg hfix

/-- `W` is a finite closed set of tokens of the stage `a0` that supports the object `x` of the
level `b`, through the derivative along `P`. -/
def IsSup (a0 P b x W : H.W) : Prop :=
  H.Fin W ∧ H.ClosedTok T.M T.d T.F a0 W ∧ T.SuppP a0 W P b x

/-- The least such set. -/
def LSup (a0 P b x W : H.W) : Prop :=
  T.IsSup a0 P b x W ∧ ∀ W', H.lt W' W → ¬ T.IsSup a0 P b x W'

/-- `x` is a member of `X0`, an object of the level `b2`, that `S` does not support. -/
def IsMov (a0 S P3 b2 b3 X0 x : H.W) : Prop :=
  T.flat.Ob x b3 ∧ T.flat.El x X0 (H.op b2 b3) ∧ ¬ T.SuppP a0 S P3 b3 x

/-- The least such member. -/
def LMov (a0 S P3 b2 b3 X0 x : H.W) : Prop :=
  T.IsMov a0 S P3 b2 b3 X0 x ∧ ∀ y, H.lt y x → ¬ T.IsMov a0 S P3 b2 b3 X0 y

/-- `z` is a level on a path of a token of the least support of the least member of `X0` that
the least support of `X0` does not support. -/
def PathLev (a0 P2 P3 b2 b3 X0 z : H.W) : Prop :=
  ∃ S x W v u, T.LSup a0 P2 b2 X0 S ∧ T.LMov a0 S P3 b2 b3 X0 x ∧ T.LSup a0 P3 b3 x W ∧
    H.op v u ∈ W ∧ z ∈ u

theorem def_isSup (a0 P b x : H.W) : Def1 H (T.IsSup a0 P b x) := by
  unfold IsSup SuppP ClosedTok IsDerP
  hdef

theorem def_isMov (a0 S P3 b2 b3 X0 : H.W) : Def1 H (T.IsMov a0 S P3 b2 b3 X0) := by
  have h1 := T.flat.defOb
  have h2 := T.flat.defEl
  unfold IsMov SuppP IsDerP
  hdef

/-- **Every object of a level of a chain has a least support at the top stage.** -/
theorem exists_lSup {t : ℕ → H.W} {k i : ℕ} {x : H.W} (hc : T.Chain t k) (hi : i ≤ k)
    (hx : x ∈ T.Tp (t i)) : ∃ W, T.LSup (t 0) (H.chainSet t i) (t i) x W := by
  obtain ⟨Sp, hfin, htok, hsupp, -⟩ := T.supp_raise hc hi hx
  obtain ⟨Cl, hClf, hClc, hsub, -⟩ :=
    exists_closure (F := T.F) T.hM T.hdM (T.proper_om hc.top) hfin htok
  exact H.least' _ (T.def_isSup _ _ _ _) (a := Cl)
    ⟨hClf, hClc, (T.suppP_iff hc hi).mpr fun g hg hfix => hsupp g hg fun v hv => hfix v (hsub v hv)⟩

/-- **The least support of a set supports every member**, when the marker is not a level on a
path of the least support of the least member that is not supported. -/
theorem rigid_all {c N m fs Xs S X0 : H.W} {t : ℕ → H.W}
    (hc : H.IsLevSeq T.d c (H.suc (H.suc (H.suc (H.suc N)))))
    (ht : T.Chain t 3) (ht0 : H.App c H.emp (t 0)) (ht1 : H.App c (H.suc H.emp) (t 1))
    (ht2 : H.App c (H.suc (H.suc H.emp)) (t 2))
    (ht3 : H.App c (H.suc (H.suc (H.suc H.emp))) (t 3))
    (hm : H.App c (H.suc (H.suc (H.suc N))) m)
    (hfsf : H.IsFun fs) (hXsf : H.IsFun Xs)
    (hfs : ∀ k b, k ∈ H.suc N → H.App c k b → ∃ f, H.App fs k f ∧ f ∈ T.Tp b)
    (hXs : ∀ k b, k ∈ H.suc (H.suc N) → H.App c (H.suc (H.suc k)) b →
      ∃ X, H.App Xs k X ∧ X ∈ T.Tp b)
    (htot : ∀ k b0 b1 b2 b3 b4 f X X' a, k ∈ H.suc N → H.App c k b0 → H.App c (H.suc k) b1 →
      H.App c (H.suc (H.suc k)) b2 → H.App c (H.suc (H.suc (H.suc k))) b3 →
      H.App c (H.suc (H.suc (H.suc (H.suc k)))) b4 → H.App fs k f → H.App Xs k X →
      H.App Xs (H.suc k) X' → a ∈ T.Tp b3 → H.Mem T.M T.d T.F b2 b3 a X →
      ∃ a', a' ∈ T.Tp b4 ∧ H.Mem T.M T.d T.F b3 b4 a' X' ∧ T.SingPair b0 b1 b2 b3 b4 f a a')
    (hinj : ∀ k b0 b1 b2 b3 b4 f X X' a1 a2 a', k ∈ H.suc N → H.App c k b0 →
      H.App c (H.suc k) b1 → H.App c (H.suc (H.suc k)) b2 →
      H.App c (H.suc (H.suc (H.suc k))) b3 → H.App c (H.suc (H.suc (H.suc (H.suc k)))) b4 →
      H.App fs k f → H.App Xs k X → H.App Xs (H.suc k) X' → a1 ∈ T.Tp b3 → a2 ∈ T.Tp b3 →
      a' ∈ T.Tp b4 → H.Mem T.M T.d T.F b2 b3 a1 X → H.Mem T.M T.d T.F b2 b3 a2 X →
      H.Mem T.M T.d T.F b3 b4 a' X' → T.SingPair b0 b1 b2 b3 b4 f a1 a' →
      T.SingPair b0 b1 b2 b3 b4 f a2 a' → a1 = a2)
    (hX0 : H.App Xs H.emp X0)
    (hS : T.LSup (t 0) (H.chainSet t 2) (t 2) X0 S)
    (hfree : ¬ T.PathLev (t 0) (H.chainSet t 2) (H.chainSet t 3) (t 2) (t 3) X0 m) :
    ∀ x, x ∈ T.Tp (t 3) → H.Mem T.M T.d T.F (t 2) (t 3) x X0 →
      T.SuppP (t 0) S (H.chainSet t 3) (t 3) x := by
  have hp3 := T.chain_proper ht 3 (by omega)
  by_contra hcon
  have hex : ∃ x, T.IsMov (t 0) S (H.chainSet t 3) (t 2) (t 3) X0 x := by
    by_contra hno
    exact hcon fun x hx hxX => by
      by_contra hns
      exact hno ⟨x, T.flat_ob.mpr ⟨hp3, hx⟩, T.flat_el.mpr hxX, hns⟩
  obtain ⟨x0, hx0⟩ := hex
  obtain ⟨x, hxm, hxmin⟩ := H.least' _ (T.def_isMov _ _ _ _ _ _) hx0
  have hxT : x ∈ T.Tp (t 3) := (T.flat_ob.mp hxm.1).2
  obtain ⟨W, hW⟩ := T.exists_lSup ht (i := 3) (by omega) hxT
  refine hxm.2.2 ((T.suppP_iff ht (by omega)).mpr ?_)
  exact T.rigid_sing hc ht ht0 ht1 ht2 ht3 hm hfsf hXsf hfs hXs htot hinj hS.1.1 hS.1.2.1
    hW.1.1 hW.1.2.1 (fun v u hvu hmu => hfree ⟨S, x, W, v, u, hS, ⟨hxm, hxmin⟩, hW, hvu, hmu⟩)
    hX0 ((T.suppP_iff ht (by omega)).mp hS.1.2.2) hxT (T.flat_el.mp hxm.2.1)
    ((T.suppP_iff ht (by omega)).mp hW.1.2.2)

/-! ## The frame of a position of a placement, and the rigidity at a position -/

variable {N : Type} [CommSemiring N] [PartialOrder N] {E : N → N} {num : N → H.W}

omit T in
theorem add_left_cancel' (ar : H.Arith E num) {a b c : N} (h : a + b = a + c) : b = c := by
  rw [add_comm a b, add_comm a c] at h
  exact ar.nf.cancel b c a h

omit T in
theorem num_add2 (ar : H.Arith E num) (a : N) : num (a + 2) = H.suc (H.suc (num a)) := by
  rw [show a + 2 = a + 1 + 1 by ring, ar.iso.succ, ar.iso.succ]

omit T in
theorem num_add3 (ar : H.Arith E num) (a : N) :
    num (a + 3) = H.suc (H.suc (H.suc (num a))) := by
  rw [show a + 3 = a + 1 + 1 + 1 by ring, ar.iso.succ, ar.iso.succ, ar.iso.succ]

omit T in
theorem num_add4 (ar : H.Arith E num) (a : N) :
    num (a + 4) = H.suc (H.suc (H.suc (H.suc (num a)))) := by
  rw [show a + 4 = a + 1 + 1 + 1 + 1 by ring, ar.iso.succ, ar.iso.succ, ar.iso.succ, ar.iso.succ]

omit T in
/-- The members of the successor of a number of the host. -/
theorem mem_suc_num (ar : H.Arith E num) {k : H.W} {D : N} (hk : k ∈ H.suc (num D)) :
    ∃ k' j : N, k = num k' ∧ k' + j = D := by
  have hle : ∃ k' : N, k = num k' ∧ k' ≤ D := by
    rcases H.mem_suc.mp hk with h | h
    · obtain ⟨i, hi, e⟩ := ar.mem_num.mp h
      exact ⟨i, e, le_trans (ar.nf.le_add i 1) hi⟩
    · exact ⟨D, h, le_refl D⟩
  obtain ⟨k', e, hle'⟩ := hle
  obtain ⟨j, hj⟩ := (ar.nf.le_iff _ _).mp hle'
  exact ⟨k', j, e, hj⟩

/-- **The levels of a placement, downwards**: a sequence `c` of `K + 1` levels with
`c i = v (b₀ + j)` for `i + j = K`. -/
theorem exists_revSeq (ar : H.Arith E num) {v : H.W} {L : N} (hvL : H.IncSeq v (num L))
    (hlv : ∀ k a, H.App v k a → T.flat.Lv a) (b₀ K : N) (hL : b₀ + K + 1 ≤ L) :
    ∃ c, H.IsLevSeq T.d c (num K) ∧
      ∀ i j : N, i + j = K → H.App c (num i) (H.lvl v (num (b₀ + j))) := by
  have hA := ar.def_Ad
  have hpos : ∀ j i : N, i + j = K → ∃ b, H.App v (num (b₀ + j)) b := fun j i e =>
    hvL.tot (ar.num_mem.mpr (le_trans ((ar.nf.le_iff _ _).mpr ⟨i, by rw [← e]; ring⟩) hL))
  have hR : Def2 H (fun i a => ∃ j s, j ∈ H.om ∧ ar.Ad i j (num K) ∧ ar.Ad (num b₀) j s ∧
      H.App v s a) := by hdef
  have key : ∀ (i : N) (a : H.W), (∃ j s, j ∈ H.om ∧ ar.Ad (num i) j (num K) ∧
      ar.Ad (num b₀) j s ∧ H.App v s a) ↔ ∃ j : N, i + j = K ∧ H.App v (num (b₀ + j)) a := by
    intro i a
    constructor
    · rintro ⟨j, s, hj, h1, h2, h3⟩
      obtain ⟨j', rfl⟩ := ar.of_om hj
      rw [ar.ad_iff] at h1 h2
      rw [h2] at h3
      exact ⟨j', (ar.num_inj h1).symm, h3⟩
    · rintro ⟨j, e, h⟩
      exact ⟨num j, num (b₀ + j), ar.num_om j, ar.ad_iff.mpr (by rw [e]), ar.ad_iff.mpr rfl, h⟩
  have hRf : ∀ i ∈ H.suc (num K), ∀ a a', (∃ j s, j ∈ H.om ∧ ar.Ad i j (num K) ∧
      ar.Ad (num b₀) j s ∧ H.App v s a) → (∃ j s, j ∈ H.om ∧ ar.Ad i j (num K) ∧
      ar.Ad (num b₀) j s ∧ H.App v s a') → a = a' := by
    intro i hi a a' h h'
    obtain ⟨i', rfl⟩ := ar.of_om (H.mem_om_of_mem (H.suc_mem_om (ar.num_om K)) hi)
    obtain ⟨j, e, hja⟩ := (key i' a).mp h
    obtain ⟨j', e', hja'⟩ := (key i' a').mp h'
    have ej : j = j' := add_left_cancel' ar (e.trans e'.symm)
    subst ej
    exact hvL.fn hja hja'
  have happ : ∀ (i : N) (a : H.W), H.App (H.mkFun (H.suc (num K)) _ hR hRf) (num i) a ↔
      num i ∈ H.suc (num K) ∧ ∃ j : N, i + j = K ∧ H.App v (num (b₀ + j)) a := fun i a =>
    H.app_mkFun.trans (and_congr Iff.rfl (key i a))
  refine ⟨H.mkFun (H.suc (num K)) _ hR hRf, ⟨ar.num_om K, ⟨H.isFun_mkFun, fun i => ?_⟩,
    fun i a h => ?_, fun i a b hi h h' => ?_⟩, fun i j e => ?_⟩
  · constructor
    · intro hi
      obtain ⟨i', j, rfl, e⟩ := mem_suc_num ar hi
      exact ⟨_, (happ i' _).mpr ⟨hi, j, e, H.lvl_spec (hpos j i' e)⟩⟩
    · rintro ⟨b, hb⟩
      exact (H.app_mkFun.mp hb).1
  · obtain ⟨hi, -⟩ := H.app_mkFun.mp h
    obtain ⟨i', j, rfl, -⟩ := mem_suc_num ar hi
    obtain ⟨-, j', -, hj'⟩ := (happ i' a).mp h
    exact hlv _ _ hj'
  · obtain ⟨i', hi', rfl⟩ := ar.mem_num.mp hi
    rw [← ar.iso.succ i'] at h'
    obtain ⟨-, j, e, hj⟩ := (happ i' a).mp h
    obtain ⟨-, j', e', hj'⟩ := (happ (i' + 1) b).mp h'
    have ej : j = j' + 1 := add_left_cancel' ar (a := i') (e.trans (by rw [← e']; ring))
    rw [ej] at hj
    exact hvL.2.2.2 _ _ _ _ hj' hj (ar.num_mem.mpr (by rw [add_assoc]))
  · have hle : i ≤ K := (ar.nf.le_iff _ _).mpr ⟨j, e⟩
    exact (happ i _).mpr ⟨H.mem_suc.mpr (ar.num_le.mpr hle), j, e, H.lvl_spec (hpos j i e)⟩

/-- **The values of a term along a placement, downwards**: a function `F` of the host with
`F i` the value at the position `b₀ + j`, for `i + j = K`. -/
theorem exists_valSeq (ar : H.Arith E num) {v : H.W} {L : N} (hvL : H.IncSeq v (num L))
    (hlv : ∀ k a, H.App v k a → T.flat.Lv a) (n b₀ K : N) (hL : b₀ + K + 1 ≤ L) :
    ∃ F, H.IsFun F ∧
      ∀ i j : N, i + j = K → H.App F (num i) (T.flat.vl ar (num n) (num (b₀ + j)) v) := by
  have hA := ar.def_Ad
  have hV := T.flat.def_vl ar
  have hv : T.flat.Plc v := ⟨⟨_, hvL⟩, hlv⟩
  have hpos : ∀ j i : N, i + j = K → ∃ b, H.App v (num (b₀ + j)) b := fun j i e =>
    hvL.tot (ar.num_mem.mpr (le_trans ((ar.nf.le_iff _ _).mpr ⟨i, by rw [← e]; ring⟩) hL))
  have hR : Def2 H (fun i y => ∃ j s, j ∈ H.om ∧ ar.Ad i j (num K) ∧ ar.Ad (num b₀) j s ∧
      T.flat.Val ar (num n) s v y) := by
    unfold FlatM.Val
    hdef
  have key : ∀ (i : N) (y : H.W), (∃ j s, j ∈ H.om ∧ ar.Ad (num i) j (num K) ∧
      ar.Ad (num b₀) j s ∧ T.flat.Val ar (num n) s v y) ↔
      ∃ j : N, i + j = K ∧ T.flat.Val ar (num n) (num (b₀ + j)) v y := by
    intro i y
    constructor
    · rintro ⟨j, s, hj, h1, h2, h3⟩
      obtain ⟨j', rfl⟩ := ar.of_om hj
      rw [ar.ad_iff] at h1 h2
      rw [h2] at h3
      exact ⟨j', (ar.num_inj h1).symm, h3⟩
    · rintro ⟨j, e, h⟩
      exact ⟨num j, num (b₀ + j), ar.num_om j, ar.ad_iff.mpr (by rw [e]), ar.ad_iff.mpr rfl, h⟩
  have hRf : ∀ i ∈ H.suc (num K), ∀ y y', (∃ j s, j ∈ H.om ∧ ar.Ad i j (num K) ∧
      ar.Ad (num b₀) j s ∧ T.flat.Val ar (num n) s v y) → (∃ j s, j ∈ H.om ∧ ar.Ad i j (num K) ∧
      ar.Ad (num b₀) j s ∧ T.flat.Val ar (num n) s v y') → y = y' := by
    intro i hi y y' h h'
    obtain ⟨i', rfl⟩ := ar.of_om (H.mem_om_of_mem (H.suc_mem_om (ar.num_om K)) hi)
    obtain ⟨j, e, hja⟩ := (key i' y).mp h
    obtain ⟨j', e', hja'⟩ := (key i' y').mp h'
    have ej : j = j' := add_left_cancel' ar (e.trans e'.symm)
    subst ej
    exact FlatM.val_fun ar hv.fn _ _ _ _ hja hja'
  refine ⟨H.mkFun (H.suc (num K)) _ hR hRf, H.isFun_mkFun, fun i j e => ?_⟩
  have hle : i ≤ K := (ar.nf.le_iff _ _).mpr ⟨j, e⟩
  exact H.app_mkFun.mpr ⟨H.mem_suc.mpr (ar.num_le.mpr hle), (key i _).mpr
    ⟨j, e, FlatM.vl_spec ar T.flat_ax hv (hpos j i e)⟩⟩

section frame

variable (ar : H.Arith E num) {v : H.W} (hv : T.flat.Plc v)
include hv

/-- **The first condition in a frame**: every member of the value of `x` has a partner in the
value of `x` one position lower. -/
theorem frame_tot (f x : N) {kb : H.W} (hp4 : ∃ b, H.App v (H.suc (H.suc (H.suc (H.suc kb)))) b)
    (h1 : T.flat.Ph1 (H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))) (H.lvl v (H.suc (H.suc (H.suc kb)))) (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc kb)))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc kb)) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc kb)) v)) {a : H.W} (ha : a ∈ T.Tp (H.lvl v (H.suc kb)))
    (haX : H.Mem T.M T.d T.F (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) a (T.flat.vl ar (num (x)) (H.suc (H.suc kb)) v)) :
    ∃ a', a' ∈ T.Tp (H.lvl v kb) ∧ H.Mem T.M T.d T.F (H.lvl v (H.suc kb)) (H.lvl v kb) a' (T.flat.vl ar (num (x)) (H.suc kb) v) ∧
      T.SingPair (H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))) (H.lvl v (H.suc (H.suc (H.suc kb)))) (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) (H.lvl v kb) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc kb)))) v) a a' := by
  have ax := T.flat_ax
  have cax := T.flat_cax
  have hp3 := hv.down hp4
  have hp2 := hv.down hp3
  have hp1 := hv.down hp2
  have hp0 := hv.down hp1
  have l32 := FlatM.plc_lt hv hp2 hp3
  have l21 := FlatM.plc_lt hv hp1 hp2
  have l10 := FlatM.plc_lt hv hp0 hp1
  have q3 : T.Proper (H.lvl v (H.suc (H.suc (H.suc kb)))) := l32.1
  have q1 : T.Proper (H.lvl v (H.suc kb)) := l10.1
  have q0 : T.Proper (H.lvl v kb) := hv.lv _ _ (H.lvl_spec hp0)
  obtain ⟨s, p, hs, hsY, hop, hpf⟩ := h1 a ((T.flat_ob' q1).mpr ha) (T.flat_el.mpr haX)
  obtain ⟨w, hw, hwX, hsg⟩ := ((FlatM.vl_us ar ax hv cax x hp2).2 s hs).mp hsY
  exact ⟨w, (T.flat_ob' q0).mp hw, T.flat_el.mp hwX, p, s,
    (T.flat_ob' q3).mp (FlatM.op_ob ax hop), (T.flat_ob' q1).mp hs, T.flat_el.mp hpf,
    (T.flat_op q3 l32.2.1 l32.2.2 l21.2.1 l21.2.2).mp hop, (T.flat_sg q1 l10.2.1 l10.2.2).mp hsg⟩

/-- **The third condition in a frame**: a member of the value of `x` is determined by its
partner. -/
theorem frame_inj (f x : N) {kb : H.W} (hp4 : ∃ b, H.App v (H.suc (H.suc (H.suc (H.suc kb)))) b)
    (h3 : T.flat.Ph3 (H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))) (H.lvl v (H.suc (H.suc (H.suc kb)))) (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc kb)))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc kb)) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc kb)) v)) {a1 a2 a' : H.W}
    (t1 : a1 ∈ T.Tp (H.lvl v (H.suc kb))) (t2 : a2 ∈ T.Tp (H.lvl v (H.suc kb))) (ha' : a' ∈ T.Tp (H.lvl v kb))
    (m1 : H.Mem T.M T.d T.F (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) a1 (T.flat.vl ar (num (x)) (H.suc (H.suc kb)) v)) (m2 : H.Mem T.M T.d T.F (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) a2 (T.flat.vl ar (num (x)) (H.suc (H.suc kb)) v))
    (m' : H.Mem T.M T.d T.F (H.lvl v (H.suc kb)) (H.lvl v kb) a' (T.flat.vl ar (num (x)) (H.suc kb) v))
    (s1 : T.SingPair (H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))) (H.lvl v (H.suc (H.suc (H.suc kb)))) (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) (H.lvl v kb) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc kb)))) v) a1 a') (s2 : T.SingPair (H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))) (H.lvl v (H.suc (H.suc (H.suc kb)))) (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) (H.lvl v kb) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc kb)))) v) a2 a') :
    a1 = a2 := by
  have ax := T.flat_ax
  have cax := T.flat_cax
  have hp3 := hv.down hp4
  have hp2 := hv.down hp3
  have hp1 := hv.down hp2
  have hp0 := hv.down hp1
  have l32 := FlatM.plc_lt hv hp2 hp3
  have l21 := FlatM.plc_lt hv hp1 hp2
  have l10 := FlatM.plc_lt hv hp0 hp1
  have q3 : T.Proper (H.lvl v (H.suc (H.suc (H.suc kb)))) := l32.1
  have q1 : T.Proper (H.lvl v (H.suc kb)) := l10.1
  have q0 : T.Proper (H.lvl v kb) := hv.lv _ _ (H.lvl_spec hp0)
  by_contra hne
  obtain ⟨p, s, hp, hs, hpf, hop, hsg⟩ := s1
  obtain ⟨p2, s', hp2', hs', hpf', hop', hsg'⟩ := s2
  have es : s' = s := T.sing_unique q1 l10.2.1 l10.2.2 hsg' hsg
  subst es
  have hsO := (T.flat_ob' q1).mpr hs'
  have hsY : T.flat.El s' (T.flat.vl ar (num (usT x)) (H.suc (H.suc kb)) v) (H.op (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb))) :=
    ((FlatM.vl_us ar ax hv cax x hp2).2 s' hsO).mpr
      ⟨a', (T.flat_ob' q0).mpr ha', T.flat_el.mpr m', (T.flat_sg q1 l10.2.1 l10.2.2).mpr hsg⟩
  exact h3 ⟨a1, s', a2, s', ⟨(T.flat_ob' q1).mpr t1, T.flat_el.mpr m1⟩, ⟨hsO, hsY⟩,
    ⟨(T.flat_ob' q1).mpr t2, T.flat_el.mpr m2⟩, ⟨hsO, hsY⟩,
    ⟨p, (T.flat_op q3 l32.2.1 l32.2.2 l21.2.1 l21.2.2).mpr hop, T.flat_el.mpr hpf⟩,
    ⟨p2, (T.flat_op q3 l32.2.1 l32.2.2 l21.2.1 l21.2.2).mpr hop', T.flat_el.mpr hpf'⟩,
    fun h => hne (h.mpr rfl)⟩

end frame

set_option maxHeartbeats 1600000 in
/-- **Rigidity at a position of a placement.** `v` is a placement, `f` and `x` are terms, and
the frames at the positions `b₀, …, b₀ + D` all satisfy the first and the third condition for
the values of `f`, `x` and `usT x`. In the frame at `b₀ + D` let `S` be the least support of the
value of `x`. If the level `v (b₀ + 1)` is not on a path of the least support of the least
member that `S` does not support, then `S` supports every member of the value of `x`. -/
theorem fixed_at (ar : H.Arith E num) {v : H.W} {L : N} (hvL : H.IncSeq v (num L))
    (hlv : ∀ k a, H.App v k a → T.flat.Lv a) {f x b₀ D : N} (hL : b₀ + (D + 4) + 1 ≤ L)
    (hflag : ∀ j : N, j ≤ D → T.flat.Ph1 (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + j))))))) (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + j)))))) (H.lvl v (H.suc (H.suc (num (b₀ + j))))) (H.lvl v (H.suc (num (b₀ + j)))) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc (num (b₀ + j)))))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + j)))) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc (num (b₀ + j)))) v) ∧
      T.flat.Ph3 (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + j))))))) (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + j)))))) (H.lvl v (H.suc (H.suc (num (b₀ + j))))) (H.lvl v (H.suc (num (b₀ + j)))) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc (num (b₀ + j)))))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + j)))) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc (num (b₀ + j)))) v))
    {S : H.W}
    (hS : T.LSup (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))) (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D))))), (H.lvl v (H.suc (num (b₀ + D))))]) 2) (H.lvl v (H.suc (H.suc (num (b₀ + D))))) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + D)))) v) S)
    (hfree : ¬ T.PathLev (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))) (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D))))), (H.lvl v (H.suc (num (b₀ + D))))]) 2)
      (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D))))), (H.lvl v (H.suc (num (b₀ + D))))]) 3) (H.lvl v (H.suc (H.suc (num (b₀ + D))))) (H.lvl v (H.suc (num (b₀ + D)))) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + D)))) v) (H.lvl v (num (b₀ + 1)))) :
    ∀ a, a ∈ T.Tp (H.lvl v (H.suc (num (b₀ + D)))) → H.Mem T.M T.d T.F (H.lvl v (H.suc (H.suc (num (b₀ + D))))) (H.lvl v (H.suc (num (b₀ + D)))) a (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + D)))) v) →
      T.SuppP (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))) S (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D))))), (H.lvl v (H.suc (num (b₀ + D))))]) 3) (H.lvl v (H.suc (num (b₀ + D)))) a := by
  have ax := T.flat_ax
  have hv : T.flat.Plc v := ⟨⟨_, hvL⟩, hlv⟩
  obtain ⟨c, hc, hcN⟩ := T.exists_revSeq ar hvL hlv b₀ (D + 4) hL
  obtain ⟨fs, hfsf, hfsN⟩ := T.exists_valSeq ar hvL hlv f b₀ (D + 4) hL
  have hL2 : b₀ + (D + 2) + 1 ≤ L := le_trans ((ar.nf.le_iff _ _).mpr ⟨2, by ring⟩) hL
  obtain ⟨Xs, hXsf, hXsN⟩ := T.exists_valSeq ar hvL hlv x b₀ (D + 2) hL2
  rw [num_add4 ar D] at hc
  have hcf := hc.2.1.1.2
  have fr4 : ∀ j k' : N, k' + j = D → ∃ b, H.App v (H.suc (H.suc (H.suc (H.suc (num (b₀ + j)))))) b := fun j k' e => by
    rw [← num_add4 ar (b₀ + j)]
    exact hvL.tot (ar.num_mem.mpr (le_trans ((ar.nf.le_iff _ _).mpr ⟨k', by rw [← e]; ring⟩) hL))
  have frame : ∀ k' j : N, k' + j = D →
      (H.App c (num k') (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + j))))))) ∧ H.App c (H.suc (num k')) (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + j)))))) ∧
        H.App c (H.suc (H.suc (num k'))) (H.lvl v (H.suc (H.suc (num (b₀ + j))))) ∧ H.App c (H.suc (H.suc (H.suc (num k')))) (H.lvl v (H.suc (num (b₀ + j)))) ∧
        H.App c (H.suc (H.suc (H.suc (H.suc (num k'))))) (H.lvl v (num (b₀ + j)))) ∧
      H.App fs (num k') (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc (num (b₀ + j)))))) v) ∧ H.App Xs (num k') (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + j)))) v) ∧
      H.App Xs (H.suc (num k')) (T.flat.vl ar (num (x)) (H.suc (num (b₀ + j))) v) := by
    intro k' j e
    have c0 := hcN k' (j + 4) (by rw [← e]; ring)
    have c1 := hcN (k' + 1) (j + 3) (by rw [← e]; ring)
    have c2 := hcN (k' + 2) (j + 2) (by rw [← e]; ring)
    have c3 := hcN (k' + 3) (j + 1) (by rw [← e]; ring)
    have c4 := hcN (k' + 4) j (by rw [← e]; ring)
    have f0 := hfsN k' (j + 4) (by rw [← e]; ring)
    have x0 := hXsN k' (j + 2) (by rw [← e]; ring)
    have x1 := hXsN (k' + 1) (j + 1) (by rw [← e]; ring)
    rw [← add_assoc, num_add4 ar (b₀ + j)] at c0 f0
    rw [ar.iso.succ k', ← add_assoc, num_add3 ar (b₀ + j)] at c1
    rw [num_add2 ar k', ← add_assoc, num_add2 ar (b₀ + j)] at c2
    rw [num_add3 ar k', ← add_assoc, ar.iso.succ (b₀ + j)] at c3
    rw [num_add4 ar k'] at c4
    rw [← add_assoc, num_add2 ar (b₀ + j)] at x0
    rw [ar.iso.succ k', ← add_assoc, ar.iso.succ (b₀ + j)] at x1
    exact ⟨⟨c0, c1, c2, c3, c4⟩, f0, x0, x1⟩
  -- the top frame
  obtain ⟨⟨t0, t1, t2, t3, -⟩, -, hX0, -⟩ := frame 0 D (zero_add D)
  rw [ar.iso.zero] at t0 t1 t2 t3 hX0
  have hq4 := fr4 D 0 (zero_add D)
  have hq3 := hv.down hq4
  have hq2 := hv.down hq3
  have hq1 := hv.down hq2
  have l43 := FlatM.plc_lt hv hq3 hq4
  have l32 := FlatM.plc_lt hv hq2 hq3
  have l21 := FlatM.plc_lt hv hq1 hq2
  have ht := T.chain4_ok l43.1 l43.2.1 l43.2.2 l32.2.1 l32.2.2 l21.2.1 l21.2.2
  have hm := hcN (D + 3) 1 (by ring)
  rw [num_add3 ar D] at hm
  refine T.rigid_all (c := c) (N := num D) (fs := fs) (Xs := Xs) hc ht t0 t1 t2 t3 hm hfsf hXsf
    ?_ ?_ ?_ ?_ hX0 hS hfree
  · intro k b hk hb
    obtain ⟨k', j, rfl, e⟩ := mem_suc_num ar hk
    obtain ⟨⟨c0, -⟩, f0, -⟩ := frame k' j e
    rw [hcf _ _ _ hb c0]
    have hp4 := fr4 j k' e
    exact ⟨_, f0, (T.flat_ob' (hv.lv _ _ (H.lvl_spec hp4))).mp (FlatM.vl_ob ar ax hv hp4)⟩
  · intro k b hk hb
    rcases H.mem_suc.mp hk with hk' | hk'
    · obtain ⟨k', j, rfl, e⟩ := mem_suc_num ar hk'
      obtain ⟨⟨-, -, c2, -⟩, -, x0, -⟩ := frame k' j e
      rw [hcf _ _ _ hb c2]
      have hp2 := hv.down (hv.down (fr4 j k' e))
      exact ⟨_, x0, (T.flat_ob' (hv.lv _ _ (H.lvl_spec hp2))).mp (FlatM.vl_ob ar ax hv hp2)⟩
    · subst hk'
      obtain ⟨⟨-, -, -, c3, -⟩, -, -, x1⟩ := frame D 0 (add_zero D)
      rw [hcf _ _ _ hb c3]
      have hp1 := hv.down (hv.down (hv.down (fr4 0 D (add_zero D))))
      exact ⟨_, x1, (T.flat_ob' (hv.lv _ _ (H.lvl_spec hp1))).mp (FlatM.vl_ob ar ax hv hp1)⟩
  · intro k b0 b1 b2 b3 b4 f' X X' a hk h0 h1 h2 h3 h4 hf hX hX' ha haX
    obtain ⟨k', j, rfl, e⟩ := mem_suc_num ar hk
    obtain ⟨⟨c0, c1, c2, c3, c4⟩, f0, x0, x1⟩ := frame k' j e
    obtain rfl := hcf _ _ _ h0 c0
    obtain rfl := hcf _ _ _ h1 c1
    obtain rfl := hcf _ _ _ h2 c2
    obtain rfl := hcf _ _ _ h3 c3
    obtain rfl := hcf _ _ _ h4 c4
    obtain rfl := hfsf.2 _ _ _ hf f0
    obtain rfl := hXsf.2 _ _ _ hX x0
    obtain rfl := hXsf.2 _ _ _ hX' x1
    have hj : j ≤ D := (ar.nf.le_iff _ _).mpr ⟨k', by rw [add_comm]; exact e⟩
    exact T.frame_tot ar hv f x (fr4 j k' e) (hflag j hj).1 ha haX
  · intro k b0 b1 b2 b3 b4 f' X X' a1 a2 a' hk h0 h1 h2 h3 h4 hf hX hX' t1' t2' ta' m1 m2 m' s1 s2
    obtain ⟨k', j, rfl, e⟩ := mem_suc_num ar hk
    obtain ⟨⟨c0, c1, c2, c3, c4⟩, f0, x0, x1⟩ := frame k' j e
    obtain rfl := hcf _ _ _ h0 c0
    obtain rfl := hcf _ _ _ h1 c1
    obtain rfl := hcf _ _ _ h2 c2
    obtain rfl := hcf _ _ _ h3 c3
    obtain rfl := hcf _ _ _ h4 c4
    obtain rfl := hfsf.2 _ _ _ hf f0
    obtain rfl := hXsf.2 _ _ _ hX x0
    obtain rfl := hXsf.2 _ _ _ hX' x1
    have hj : j ≤ D := (ar.nf.le_iff _ _).mpr ⟨k', by rw [add_comm]; exact e⟩
    exact T.frame_inj ar hv f x (fr4 j k' e) (hflag j hj).2 t1' t2' ta' m1 m2 m' s1 s2

section frame

variable (ar : H.Arith E num) {v : H.W} (hv : T.flat.Plc v)
include hv

/-- **Conditions 1 and 3 give a one-to-one map** of the host from the members of the value of
`x` into the members of the value of `x` one position lower. -/
theorem flag_inj (f x : N) {kb : H.W} (hp4 : ∃ b, H.App v (H.suc (H.suc (H.suc (H.suc kb)))) b)
    (h1 : T.flat.Ph1 (H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))) (H.lvl v (H.suc (H.suc (H.suc kb)))) (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc kb)))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc kb)) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc kb)) v))
    (h3 : T.flat.Ph3 (H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))) (H.lvl v (H.suc (H.suc (H.suc kb)))) (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc kb)))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc kb)) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc kb)) v)) {Y Y' : H.W}
    (hY : ∀ a, a ∈ Y ↔ T.flat.Ob a (H.lvl v (H.suc kb)) ∧ T.flat.El a (T.flat.vl ar (num (x)) (H.suc (H.suc kb)) v) (H.op (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb))))
    (hY' : ∀ b, b ∈ Y' ↔ T.flat.Ob b (H.lvl v kb) ∧ ∃ s, T.flat.Ob s (H.lvl v (H.suc kb)) ∧
      T.flat.El s (T.flat.vl ar (num (usT x)) (H.suc (H.suc kb)) v) (H.op (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb))) ∧ T.flat.IsSg (H.lvl v (H.suc kb)) (H.lvl v kb) b s) :
    H.Embeds146 Y Y' := by
  have ax := T.flat_ax
  have cax := T.flat_cax
  have hp3 := hv.down hp4
  have hp2 := hv.down hp3
  have hp1 := hv.down hp2
  have hp0 := hv.down hp1
  have l10 := FlatM.plc_lt hv hp0 hp1
  have hO := T.flat.defOb
  have hE := T.flat.defEl
  have sY : ∀ b s, b ∈ Y' → T.flat.IsSg (H.lvl v (H.suc kb)) (H.lvl v kb) b s →
      T.flat.Ob s (H.lvl v (H.suc kb)) ∧ T.flat.El s (T.flat.vl ar (num (usT x)) (H.suc (H.suc kb)) v) (H.op (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb))) := fun b s hb hsg => by
    obtain ⟨-, s0, hs0, hs0Y, hsg0⟩ := (hY' b).mp hb
    rw [FlatM.sg_unique ax l10 hsg hsg0]
    exact ⟨hs0, hs0Y⟩
  have hR : Def2 H (fun a b => b ∈ Y' ∧ ∃ s p, T.flat.IsSg (H.lvl v (H.suc kb)) (H.lvl v kb) b s ∧ T.flat.IsOp (H.lvl v (H.suc (H.suc (H.suc kb)))) (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) a s p ∧
      T.flat.El p (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc kb)))) v) (H.op (H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))) (H.lvl v (H.suc (H.suc (H.suc kb)))))) := by hdef
  have hRf : ∀ a ∈ Y, ∀ b b', (b ∈ Y' ∧ ∃ s p, T.flat.IsSg (H.lvl v (H.suc kb)) (H.lvl v kb) b s ∧
      T.flat.IsOp (H.lvl v (H.suc (H.suc (H.suc kb)))) (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) a s p ∧ T.flat.El p (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc kb)))) v) (H.op (H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))) (H.lvl v (H.suc (H.suc (H.suc kb)))))) →
      (b' ∈ Y' ∧ ∃ s p, T.flat.IsSg (H.lvl v (H.suc kb)) (H.lvl v kb) b' s ∧ T.flat.IsOp (H.lvl v (H.suc (H.suc (H.suc kb)))) (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) a s p ∧
        T.flat.El p (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc kb)))) v) (H.op (H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))) (H.lvl v (H.suc (H.suc (H.suc kb)))))) → b = b' := by
    rintro a ha b b' ⟨hb, s, p, hsg, hop, hpf⟩ ⟨hb', s', p', hsg', hop', hpf'⟩
    by_contra hne
    refine h3 ⟨a, s, a, s', (hY a).mp ha, sY b s hb hsg, (hY a).mp ha, sY b' s' hb' hsg',
      ⟨p, hop, hpf⟩, ⟨p', hop', hpf'⟩, fun hiff => hne ?_⟩
    have es : s = s' := hiff.mp rfl
    rw [← es] at hsg'
    exact FlatM.sg_inj ax ((hY' b).mp hb).1 hsg hsg'
  refine ⟨H.mkFun Y _ hR hRf, H.isFun_mkFun, fun a => ⟨fun h => ?_, fun ⟨b, hab⟩ =>
    (H.app_mkFun.mp hab).1⟩, fun _ ⟨_, hab⟩ => (H.app_mkFun.mp hab).2.1,
    fun a a2 b h h' => ?_⟩
  · obtain ⟨aO, aE⟩ := (hY a).mp h
    obtain ⟨s, p, hs, hsY, hop, hpf⟩ := h1 a aO aE
    obtain ⟨w, hw, hwX, hsg⟩ := ((FlatM.vl_us ar ax hv cax x hp2).2 s hs).mp hsY
    exact ⟨w, H.app_mkFun.mpr ⟨h, (hY' w).mpr ⟨hw, s, hs, hsY, hsg⟩, s, p, hsg, hop, hpf⟩⟩
  · obtain ⟨ha, hb, s, p, hsg, hop, hpf⟩ := H.app_mkFun.mp h
    obtain ⟨ha2, -, s', p', hsg', hop', hpf'⟩ := H.app_mkFun.mp h'
    have es : s' = s := FlatM.sg_unique ax l10 hsg' hsg
    subst es
    by_contra hne
    exact h3 ⟨a, s', a2, s', (hY a).mp ha, sY b s' hb hsg, (hY a2).mp ha2, sY b s' hb hsg,
      ⟨p, hop, hpf⟩, ⟨p', hop', hpf'⟩, fun hiff => hne (hiff.mpr rfl)⟩

end frame

set_option maxHeartbeats 6400000 in
/-- **The graph of the singleton map exists at a position of a placement.** In the frames at
the positions `b₀, …, b₀ + D + 1` the first and the third condition hold for the values of `f`,
`x` and `usT x`. If the level `v (b₀ + 1)` is not
on a path of the least support of a least unsupported member, in the top frame and in the
frame below it, then some object satisfies the selection condition of the symbol `SG` at the
position `b₀ + D + 5`, for the values of `x` and `usT x` at the position `b₀ + D + 3`. -/
theorem sg_at (ar : H.Arith E num) {v : H.W} {L : N} (hvL : H.IncSeq v (num L))
    (hlv : ∀ k a, H.App v k a → T.flat.Lv a) {f x b₀ D : N} (hL : b₀ + (D + 5) + 1 ≤ L)
    (hflag : ∀ j : N, j ≤ D + 1 → T.flat.Ph1 (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + j))))))) (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + j)))))) (H.lvl v (H.suc (H.suc (num (b₀ + j))))) (H.lvl v (H.suc (num (b₀ + j)))) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc (num (b₀ + j)))))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + j)))) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc (num (b₀ + j)))) v) ∧
      T.flat.Ph3 (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + j))))))) (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + j)))))) (H.lvl v (H.suc (H.suc (num (b₀ + j))))) (H.lvl v (H.suc (num (b₀ + j)))) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc (num (b₀ + j)))))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + j)))) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc (num (b₀ + j)))) v))
    (hfreeU : ¬ T.PathLev (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + (D + 1)))))))) (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + (D + 1)))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + (D + 1))))))), (H.lvl v (H.suc (H.suc (num (b₀ + (D + 1)))))), (H.lvl v (H.suc (num (b₀ + (D + 1)))))]) 2)
      (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + (D + 1)))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + (D + 1))))))), (H.lvl v (H.suc (H.suc (num (b₀ + (D + 1)))))), (H.lvl v (H.suc (num (b₀ + (D + 1)))))]) 3) (H.lvl v (H.suc (H.suc (num (b₀ + (D + 1)))))) (H.lvl v (H.suc (num (b₀ + (D + 1))))) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + (D + 1))))) v) (H.lvl v (num (b₀ + 1))))
    (hfreeL : ¬ T.PathLev (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))) (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D))))), (H.lvl v (H.suc (num (b₀ + D))))]) 2)
      (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D))))), (H.lvl v (H.suc (num (b₀ + D))))]) 3) (H.lvl v (H.suc (H.suc (num (b₀ + D))))) (H.lvl v (H.suc (num (b₀ + D)))) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + D)))) v) (H.lvl v (num (b₀ + 1)))) :
    ∃ y', T.flat.Tn 22 y' (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + (D + 1))))) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc (num (b₀ + (D + 1))))) v) (H.suc (H.suc (H.suc (H.suc (num (b₀ + (D + 1))))))) v := by
  have ax := T.flat_ax
  have cax := T.flat_cax
  have hv : T.flat.Plc v := ⟨⟨_, hvL⟩, hlv⟩
  have eU : num (b₀ + (D + 1)) = H.suc (num (b₀ + D)) := by rw [← add_assoc, ar.iso.succ]
  have hp5 : ∃ b, H.App v (H.suc (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))) b := by
    have h := hvL.tot (ar.num_mem.mpr (le_trans (le_of_eq
      (show b₀ + D + 1 + 4 + 1 = b₀ + (D + 5) + 1 by ring)) hL))
    rw [num_add4 ar (b₀ + D + 1), ar.iso.succ (b₀ + D)] at h
    exact h
  have hp4 := hv.down hp5
  have hp3 := hv.down hp4
  have hp2 := hv.down hp3
  have hp1 := hv.down hp2
  have l54 := FlatM.plc_lt hv hp4 hp5
  have l43 := FlatM.plc_lt hv hp3 hp4
  have l32 := FlatM.plc_lt hv hp2 hp3
  have l21 := FlatM.plc_lt hv hp1 hp2
  have q5 : T.Proper (H.lvl v (H.suc (H.suc (H.suc (H.suc (H.suc (num (b₀ + D)))))))) := l54.1
  have q4 : T.Proper (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))) := l43.1
  have q3 : T.Proper (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))) := l32.1
  have q2 : T.Proper (H.lvl v (H.suc (H.suc (num (b₀ + D))))) := l21.1
  have q1 : T.Proper (H.lvl v (H.suc (num (b₀ + D)))) := hv.lv _ _ (H.lvl_spec hp1)
  have hfU := hflag (D + 1) (le_refl _)
  rw [eU] at hfreeU hfU ⊢
  have ht := T.chain5_ok q5 l54.2.1 l54.2.2 l43.2.1 l43.2.2 l32.2.1 l32.2.2 l21.2.1 l21.2.2
  have hXU : (T.flat.vl ar (num (x)) (H.suc (H.suc (H.suc (num (b₀ + D))))) v) ∈ T.Tp (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))) := (T.flat_ob' q3).mp (FlatM.vl_ob ar ax hv hp3)
  have hXL : (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + D)))) v) ∈ T.Tp (H.lvl v (H.suc (H.suc (num (b₀ + D))))) := (T.flat_ob' q2).mp (FlatM.vl_ob ar ax hv hp2)
  obtain ⟨SU, hSU⟩ := T.exists_lSup (T.chain_le ht (show 3 ≤ 4 by omega)) (i := 2) (by omega) hXU
  obtain ⟨SL, hSL⟩ := T.exists_lSup (T.chain_shift ht) (i := 2) (by omega) hXL
  -- rigidity in the two frames
  have fixU : ∀ a, a ∈ T.Tp (H.lvl v (H.suc (H.suc (num (b₀ + D))))) → H.Mem T.M T.d T.F (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))) (H.lvl v (H.suc (H.suc (num (b₀ + D))))) a (T.flat.vl ar (num (x)) (H.suc (H.suc (H.suc (num (b₀ + D))))) v) →
      T.SuppP (H.lvl v (H.suc (H.suc (H.suc (H.suc (H.suc (num (b₀ + D)))))))) SU (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (H.suc (num (b₀ + D)))))))), (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D)))))]) 3) (H.lvl v (H.suc (H.suc (num (b₀ + D))))) a := by
    have h := T.fixed_at ar hvL hlv (f := f) (x := x) (b₀ := b₀) (D := D + 1) (S := SU)
      (by rw [show D + 1 + 4 = D + 5 by ring]; exact hL) hflag (by rw [eU]; exact hSU)
      (by rw [eU]; exact hfreeU)
    rw [eU] at h
    exact h
  have fixL : ∀ b, b ∈ T.Tp (H.lvl v (H.suc (num (b₀ + D)))) → H.Mem T.M T.d T.F (H.lvl v (H.suc (H.suc (num (b₀ + D))))) (H.lvl v (H.suc (num (b₀ + D)))) b (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + D)))) v) →
      T.SuppP (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))) SL (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D))))), (H.lvl v (H.suc (num (b₀ + D))))]) 3) (H.lvl v (H.suc (num (b₀ + D)))) b :=
    T.fixed_at ar hvL hlv (f := f) (x := x) (b₀ := b₀) (D := D) (S := SL)
      (le_trans ((ar.nf.le_iff _ _).mpr ⟨1, by ring⟩) hL)
      (fun j hj => hflag j (le_trans hj (ar.nf.le_add D 1))) hSL hfreeL
  -- the two sets and their canonical enumerations
  obtain ⟨Y, hY0⟩ := H.sep' (T.Tp (H.lvl v (H.suc (H.suc (num (b₀ + D)))))) (fun a => H.Mem T.M T.d T.F (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))) (H.lvl v (H.suc (H.suc (num (b₀ + D))))) a (T.flat.vl ar (num (x)) (H.suc (H.suc (H.suc (num (b₀ + D))))) v)) (by hdef)
  have hY : ∀ a, a ∈ Y ↔ T.flat.Ob a (H.lvl v (H.suc (H.suc (num (b₀ + D))))) ∧ T.flat.El a (T.flat.vl ar (num (x)) (H.suc (H.suc (H.suc (num (b₀ + D))))) v) (H.op (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))) (H.lvl v (H.suc (H.suc (num (b₀ + D)))))) := fun a =>
    (hY0 a).trans (and_congr (T.flat_ob' q2).symm T.flat_el.symm)
  obtain ⟨Y', hY0'⟩ := H.sep' (T.Tp (H.lvl v (H.suc (num (b₀ + D))))) (fun b => ∃ s, T.flat.Ob s (H.lvl v (H.suc (H.suc (num (b₀ + D))))) ∧
    T.flat.El s (T.flat.vl ar (num (usT x)) (H.suc (H.suc (H.suc (num (b₀ + D))))) v) (H.op (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))) (H.lvl v (H.suc (H.suc (num (b₀ + D)))))) ∧ T.flat.IsSg (H.lvl v (H.suc (H.suc (num (b₀ + D))))) (H.lvl v (H.suc (num (b₀ + D)))) b s) (by
      have h1 := T.flat.defOb
      have h2 := T.flat.defEl
      hdef)
  have hY' : ∀ b, b ∈ Y' ↔ T.flat.Ob b (H.lvl v (H.suc (num (b₀ + D)))) ∧ ∃ s, T.flat.Ob s (H.lvl v (H.suc (H.suc (num (b₀ + D))))) ∧
      T.flat.El s (T.flat.vl ar (num (usT x)) (H.suc (H.suc (H.suc (num (b₀ + D))))) v) (H.op (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))) (H.lvl v (H.suc (H.suc (num (b₀ + D)))))) ∧ T.flat.IsSg (H.lvl v (H.suc (H.suc (num (b₀ + D))))) (H.lvl v (H.suc (num (b₀ + D)))) b s := fun b =>
    (hY0' b).trans (and_congr (T.flat_ob' q1).symm Iff.rfl)
  obtain ⟨J, e, hC⟩ := H.exists_canEn Y
  obtain ⟨J', e', hC'⟩ := H.exists_canEn Y'
  have hhR : Def2 H (fun a b => ∃ j, H.App e j a ∧ H.App e' j b) := by hdef
  have hhf : ∀ a ∈ Y, ∀ b b', (∃ j, H.App e j a ∧ H.App e' j b) →
      (∃ j, H.App e j a ∧ H.App e' j b') → b = b' := by
    rintro a - b b' ⟨j, h1, h2⟩ ⟨j', h1', h2'⟩
    rw [hC.1.2.2.2 _ _ _ h1' h1] at h2'
    exact hC'.1.1.2 _ _ _ h2 h2'
  -- the support of the pairs
  obtain ⟨Sr, hSrf, hSr⟩ := exists_raise (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (H.suc (num (b₀ + D)))))))), (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D))))), (H.lvl v (H.suc (num (b₀ + D))))]) 1)
    hSL.1.1 (fun w hw => by
      obtain ⟨t', p, e0, -⟩ := hSL.1.2.1.1 w hw
      exact ⟨t', p, e0⟩)
  have hSpt : ∀ w, w ∈ H.bun SU Sr → H.IsTok T.M T.d (H.lvl v (H.suc (H.suc (H.suc (H.suc (H.suc (num (b₀ + D)))))))) w := fun w hw => by
    rcases H.mem_bun.mp hw with h | h
    · exact hSU.1.2.1.1 w h
    · obtain ⟨v0, u0, hvu, e0⟩ := (hSr w).mp h
      rw [e0]
      exact T.tok_raiseN ht 1 (by omega) v0 u0 (hSL.1.2.1.1 _ hvu)
  obtain ⟨y, hy, hmem⟩ := T.sg_exists (h := H.mkFun Y _ hhR hhf) ht (H.fin_bun hSU.1.1 hSrf) hSpt
    (fun a b hab => by
      obtain ⟨haY, j, hja, hjb⟩ := H.app_mkFun.mp hab
      have haT := (hY0 a).mp haY
      have hbY' : b ∈ Y' := (hC'.1.2.2.1 b).mpr ⟨j, hjb⟩
      obtain ⟨hbT, s, hs, hsY, hsg⟩ := (hY0' b).mp hbY'
      obtain ⟨w, hw, hwX, hsg'⟩ := ((FlatM.vl_us ar ax hv cax x hp3).2 s hs).mp hsY
      have ew : b = w := FlatM.sg_inj ax ((T.flat_ob' q1).mpr hbT) hsg hsg'
      have hbX : H.Mem T.M T.d T.F (H.lvl v (H.suc (H.suc (num (b₀ + D))))) (H.lvl v (H.suc (num (b₀ + D)))) b (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + D)))) v) := by
        rw [ew]
        exact T.flat_el.mp hwX
      refine ⟨haT.1, hbT, fun π hπ hfix => ⟨?_, ?_⟩⟩
      · exact (T.suppP_iff (T.chain_le ht (show 3 ≤ 4 by omega)) (i := 3) (by omega)).mp
          (fixU a haT.1 haT.2) π hπ (fun v' hv' => hfix v' (H.mem_bun.mpr (Or.inl hv')))
      · have hg1 := T.derN_aut ht hπ 1 (by omega)
        have hfixL : ∀ w', w' ∈ SL →
            H.App (T.derN (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (H.suc (num (b₀ + D)))))))), (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D))))), (H.lvl v (H.suc (num (b₀ + D))))]) π 1) w' w' := fun w' hw' => by
          obtain ⟨t', p, e0, -, hty, -⟩ := hSL.1.2.1.1 w' hw'
          rw [e0]
          refine T.derN_app ht hπ 1 (by omega) t' t' p hty ?_
          exact hfix _ (H.mem_bun.mpr (Or.inr ((hSr _).mpr ⟨t', p, e0 ▸ hw', rfl⟩)))
        have h := (T.suppP_iff (T.chain_shift ht) (i := 3) (by omega)).mp (fixL b hbT hbX) _
          hg1 hfixL
        rw [T.derN_shift (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (H.suc (num (b₀ + D)))))))), (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D))))), (H.lvl v (H.suc (num (b₀ + D))))]) π 3] at h
        exact h)
  refine ⟨y, (H.lvl v (H.suc (H.suc (H.suc (H.suc (H.suc (num (b₀ + D)))))))), (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D))))), (H.lvl v (H.suc (num (b₀ + D)))), H.lvl_spec hp5, H.lm1_suc.mpr (H.lvl_spec hp4),
    H.lm2_suc.mpr (H.lm1_suc.mpr (H.lvl_spec hp3)),
    H.lm3_suc.mpr (H.lm2_suc.mpr (H.lm1_suc.mpr (H.lvl_spec hp2))),
    H.lm4_suc.mpr (H.lm3_suc.mpr (H.lm2_suc.mpr (H.lm1_suc.mpr (H.lvl_spec hp1)))),
    (T.flat_ob' q5).mpr hy, Y, Y', J, J', e, e', hY, hY', hC, hC', fun p hp => ?_⟩
  refine (T.flat_el.trans (hmem p ((T.flat_ob' q4).mp hp))).trans ⟨?_, ?_⟩
  · rintro ⟨a, b, hab, s, hs, hop, hsg⟩
    obtain ⟨-, j, hja, hjb⟩ := H.app_mkFun.mp hab
    exact ⟨j, a, b, s, hja, hjb, (T.flat_sg q2 l21.2.1 l21.2.2).mpr hsg,
      (T.flat_op q4 l43.2.1 l43.2.2 l32.2.1 l32.2.2).mpr hop⟩
  · rintro ⟨j, a, b, s, hja, hjb, hsg, hop⟩
    exact ⟨a, b, H.app_mkFun.mpr ⟨(hC.1.2.2.1 a).mpr ⟨j, hja⟩, j, hja, hjb⟩, s,
      (T.flat_ob' q2).mp hsg.1, (T.flat_op q4 l43.2.1 l43.2.2 l32.2.1 l32.2.2).mp hop,
      (T.flat_sg q2 l21.2.1 l21.2.2).mp hsg⟩

/-! ### Index sets -/

/-- `Z` contains the members of every set that is a subset of `w` or precedes one in the order
of the host. -/
def IsBd (w Z : H.W) : Prop :=
  ∀ Y J j, H.Sub Y w → (J = Y ∨ H.lt J Y) → j ∈ J → j ∈ Z

/-- Bound the original labels using the image of their composite embedding.
No inclusion of successive canonical index sets is required. -/
theorem bound_embeds {Y e J L Z : H.W} (hC : H.CanEn Y J e)
    (h : H.Embeds146 J L) (hZ : IsBd L Z) :
    ∀ j, j ∈ J → j ∈ Z := by
  obtain ⟨g, hg, dg, rg, ig⟩ := h
  obtain ⟨U, hU⟩ := H.sep' L (fun c => ∃ a, H.App g a c) (by hdef)
  have he : H.Bij g J U :=
    ⟨hg, dg, fun c => (hU c).trans ⟨fun k => k.2, fun k => ⟨rg c k,k⟩⟩, ig⟩
  intro j hj
  refine hZ U J j (fun c hc => ((hU c).mp hc).1) ?_ hj
  rcases H.lt_tri J U with h | h | h
  · exact Or.inr h
  · exact Or.inl h
  · exact (hC.2.1 U _ h (bij_comp (bij_inv he) hC.1)).elim

/-- `J` is the index set of the members of `X` among the objects of the level `a0`. -/
def IdxSet (a1 a0 X J : H.W) : Prop :=
  ∃ Y e, (∀ z, z ∈ Y ↔ T.flat.Ob z a0 ∧ T.flat.El z X (H.op a1 a0)) ∧ H.CanEn Y J e

/-- `j` is the index of `c` among the members of `X`. -/
def IdxOf (a1 a0 X c j : H.W) : Prop :=
  ∃ Y J e, (∀ z, z ∈ Y ↔ T.flat.Ob z a0 ∧ T.flat.El z X (H.op a1 a0)) ∧ H.CanEn Y J e ∧
    H.App e j c

theorem idxSet_ex {a0 : H.W} (ha0 : T.Proper a0) (a1 X : H.W) : ∃ J, T.IdxSet a1 a0 X J := by
  have hE := T.flat.defEl
  obtain ⟨Y, hY⟩ := H.sep' (T.Tp a0) (fun z => T.flat.El z X (H.op a1 a0)) (by hdef)
  obtain ⟨J, e, hC⟩ := H.exists_canEn Y
  exact ⟨J, Y, e, fun z => (hY z).trans (and_congr (T.flat_ob' ha0).symm Iff.rfl), hC⟩

theorem idxSet_unique {a1 a0 X J J' : H.W} (h : T.IdxSet a1 a0 X J) (h' : T.IdxSet a1 a0 X J') :
    J = J' := by
  obtain ⟨Y, e, hY, hC⟩ := h
  obtain ⟨Y', e', hY', hC'⟩ := h'
  have eY : Y = Y' := H.ext' fun z => (hY z).trans (hY' z).symm
  subst eY
  exact (canEn_unique hC hC').1

theorem idxOf_set {a1 a0 X c j : H.W} (h : T.IdxOf a1 a0 X c j) :
    ∃ J, T.IdxSet a1 a0 X J ∧ j ∈ J := by
  obtain ⟨Y, J, e, hY, hC, hj⟩ := h
  exact ⟨J, ⟨Y, e, hY, hC⟩, (hC.1.2.1 j).mpr ⟨c, hj⟩⟩

theorem idxOf_fun {a1 a0 X c j j' : H.W} (h : T.IdxOf a1 a0 X c j) (h' : T.IdxOf a1 a0 X c j') :
    j = j' := by
  obtain ⟨Y, J, e, hY, hC, hj⟩ := h
  obtain ⟨Y', J', e', hY', hC', hj'⟩ := h'
  have eY : Y = Y' := H.ext' fun z => (hY z).trans (hY' z).symm
  subst eY
  obtain ⟨-, rfl⟩ := canEn_unique hC hC'
  exact hC.1.2.2.2 _ _ _ hj hj'

theorem lSup_unique {a0 Pa b x W W' : H.W} (h : T.LSup a0 Pa b x W) (h' : T.LSup a0 Pa b x W') :
    W = W' := by
  rcases H.lt_tri W W' with hl | hl | hl
  · exact (h'.2 W hl h.1).elim
  · exact hl
  · exact (h.2 W' hl h'.1).elim

theorem lMov_unique {a0 S Pb b2 b3 X0 x x' : H.W} (h : T.LMov a0 S Pb b2 b3 X0 x)
    (h' : T.LMov a0 S Pb b2 b3 X0 x') : x = x' := by
  rcases H.lt_tri x x' with hl | hl | hl
  · exact (h'.2 x hl h.1).elim
  · exact hl
  · exact (h.2 x' hl h'.1).elim

/-- **The levels on the paths form a finite set.** -/
theorem pathLev_fin (a0 Pa Pb b2 b3 X0 : H.W) :
    ∃ Q, H.Fin Q ∧ ∀ z, T.PathLev a0 Pa Pb b2 b3 X0 z → z ∈ Q := by
  by_cases h : ∃ z, T.PathLev a0 Pa Pb b2 b3 X0 z
  · obtain ⟨z0, S, x, W, -, -, hS, hx, hW, -, -⟩ := h
    obtain ⟨Q, hQ, hQm⟩ := H.fin_paths hW.1.1 (fun v u hvu => by
      obtain ⟨t, p, e, hp, -⟩ := hW.1.2.1.1 _ hvu
      rw [(H.op_inj e).2]
      exact hp.2)
    refine ⟨Q, hQ, fun z hz => ?_⟩
    obtain ⟨S', x', W', v, u, hS', hx', hW', hvu, hzu⟩ := hz
    have eS : S' = S := T.lSup_unique hS' hS
    subst eS
    have ex : x' = x := T.lMov_unique hx' hx
    subst ex
    have eW : W' = W := T.lSup_unique hW' hW
    subst eW
    exact hQm v u z hvu hzu
  · exact ⟨H.emp, H.fin_emp, fun z hz => (h ⟨z, hz⟩).elim⟩

/-- The level at the position `m` of `v` is on a path of the least support of the least member
of the value of `x` that the least support of that value does not support, for the frame with
the base `k`. -/
def MarkV (ar : H.Arith E num) (v : H.W) (x k m : N) : Prop :=
  T.PathLev (H.lvl v (num (k + 4)))
    (H.chainSet (H.chainL [H.lvl v (num (k + 4)), H.lvl v (num (k + 3)), H.lvl v (num (k + 2)),
      H.lvl v (num (k + 1))]) 2)
    (H.chainSet (H.chainL [H.lvl v (num (k + 4)), H.lvl v (num (k + 3)), H.lvl v (num (k + 2)),
      H.lvl v (num (k + 1))]) 3)
    (H.lvl v (num (k + 2))) (H.lvl v (num (k + 1))) (T.flat.vl ar (num x) (num (k + 2)) v)
    (H.lvl v (num m))

theorem markV_iff (ar : H.Arith E num) (v : H.W) (x k m : N) {kb : H.W} (hkb : kb = num k) :
    T.MarkV ar v x k m ↔ T.PathLev (H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))) (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))), (H.lvl v (H.suc (H.suc (H.suc kb)))), (H.lvl v (H.suc (H.suc kb))), (H.lvl v (H.suc kb))]) 2)
      (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))), (H.lvl v (H.suc (H.suc (H.suc kb)))), (H.lvl v (H.suc (H.suc kb))), (H.lvl v (H.suc kb))]) 3) (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) (T.flat.vl ar (num (x)) (H.suc (H.suc kb)) v) (H.lvl v (num m)) := by
  subst hkb
  unfold MarkV
  rw [num_add4 ar k, num_add3 ar k, num_add2 ar k, ar.iso.succ k]

section frame2

variable (ar : H.Arith E num) {v : H.W} (hv : T.flat.Plc v)
include hv

/-- The members of the value of `x` one position lower, by their singletons. -/
theorem ext_us (x : N) {kb b : H.W} (hp2 : ∃ b, H.App v (H.suc (H.suc kb)) b) (hb : T.flat.Ob b (H.lvl v kb)) :
    (∃ s, T.flat.Ob s (H.lvl v (H.suc kb)) ∧ T.flat.El s (T.flat.vl ar (num (usT x)) (H.suc (H.suc kb)) v) (H.op (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb))) ∧ T.flat.IsSg (H.lvl v (H.suc kb)) (H.lvl v kb) b s) ↔
      T.flat.El b (T.flat.vl ar (num (x)) (H.suc kb) v) (H.op (H.lvl v (H.suc kb)) (H.lvl v kb)) := by
  have ax := T.flat_ax
  have cax := T.flat_cax
  have hp1 := hv.down hp2
  have hp0 := hv.down hp1
  have l10 := FlatM.plc_lt hv hp0 hp1
  constructor
  · rintro ⟨s, hs, hsY, hsg⟩
    obtain ⟨w, hw, hwX, hsg'⟩ := ((FlatM.vl_us ar ax hv cax x hp2).2 s hs).mp hsY
    rw [FlatM.sg_inj ax hb hsg hsg']
    exact hwX
  · intro hE
    obtain ⟨s, hs⟩ := ax.sing (H.lvl v (H.suc kb)) (H.lvl v kb) b l10 hb
    exact ⟨s, hs.1, ((FlatM.vl_us ar ax hv cax x hp2).2 s hs.1).mpr ⟨b, hb, hE, hs⟩, hs⟩

/-- **The index set embeds into the next lower one**, in a frame in
which conditions 1 and 3 hold. -/
theorem idx_slide (f x : N) {kb : H.W} (hp4 : ∃ b, H.App v (H.suc (H.suc (H.suc (H.suc kb)))) b)
    (h1 : T.flat.Ph1 (H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))) (H.lvl v (H.suc (H.suc (H.suc kb)))) (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc kb)))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc kb)) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc kb)) v))
    (h3 : T.flat.Ph3 (H.lvl v (H.suc (H.suc (H.suc (H.suc kb))))) (H.lvl v (H.suc (H.suc (H.suc kb)))) (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc kb)))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc kb)) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc kb)) v)) {J J' : H.W}
    (hJ : T.IdxSet (H.lvl v (H.suc (H.suc kb))) (H.lvl v (H.suc kb)) (T.flat.vl ar (num (x)) (H.suc (H.suc kb)) v) J) (hJ' : T.IdxSet (H.lvl v (H.suc kb)) (H.lvl v kb) (T.flat.vl ar (num (x)) (H.suc kb) v) J') : H.Embeds146 J J' := by
  obtain ⟨Y, e, hY, hC⟩ := hJ
  obtain ⟨Y0, e0, hY0, hC0⟩ := hJ'
  have hp3 := hv.down hp4
  have hp2 := hv.down hp3
  have hg := T.flag_inj ar hv f x hp4 h1 h3 hY
    (fun b => (hY0 b).trans (and_congr_right fun hb => (T.ext_us ar hv x hp2 hb).symm))
  exact ((embeds_of_bij hC.1).trans hg).trans (embeds_of_bij (bij_inv hC0.1))

/-- The same, with the positions as numbers and the conditions as atoms. -/
theorem idx_slide' (f x k : N) (hp5 : ∃ b, H.App v (num (k + 5)) b)
    (h1 : T.flat.Tin ar f (k1T f (kwT x)) (num (k + 4)) v)
    (h3 : T.flat.Tin ar f (k3T f (kwT x)) (num (k + 4)) v) {J J' : H.W}
    (hJ : T.IdxSet (H.lvl v (num (k + 2))) (H.lvl v (num (k + 1)))
      (T.flat.vl ar (num x) (num (k + 2)) v) J)
    (hJ' : T.IdxSet (H.lvl v (num (k + 1))) (H.lvl v (num k))
      (T.flat.vl ar (num x) (num (k + 1)) v) J') : H.Embeds146 J J' := by
  have ax := T.flat_ax
  have e5 : num (k + 5) = H.suc (H.suc (H.suc (H.suc (H.suc (num k))))) := by
    rw [show k + 5 = k + 4 + 1 by ring, ar.iso.succ, num_add4 ar k]
  rw [e5] at hp5
  rw [num_add4 ar k] at h1 h3
  rw [num_add2 ar k, ar.iso.succ k] at hJ
  rw [ar.iso.succ k] at hJ'
  exact T.idx_slide ar hv f x (kb := num k) (hv.down hp5)
    ((FlatM.tin_k1 ar ax hv f x hp5).mp h1)
    ((FlatM.tin_k3 ar ax hv f x hp5).mp h3) hJ hJ'

end frame2

/-- The index set at the position `kp` of `v`, as a relation. -/
def IdxSetV (ar : H.Arith E num) (xn v kp J : H.W) : Prop :=
  ∃ a1 a0 X, H.App v (H.suc kp) a1 ∧ H.App v kp a0 ∧ T.flat.Val ar xn (H.suc kp) v X ∧
    T.IdxSet a1 a0 X J

theorem idxSetV_iff (ar : H.Arith E num) {v : H.W} (hv : T.flat.Plc v) (x k : N)
    (hp1 : ∃ b, H.App v (num (k + 1)) b) (J : H.W) :
    T.IdxSetV ar (num x) v (num k) J ↔ T.IdxSet (H.lvl v (num (k + 1))) (H.lvl v (num k))
      (T.flat.vl ar (num x) (num (k + 1)) v) J := by
  have ax := T.flat_ax
  have hp1' := hp1
  rw [ar.iso.succ k] at hp1'
  rw [ar.iso.succ k]
  constructor
  · rintro ⟨a1, a0, X, g1, g0, gX, gJ⟩
    rw [H.lvl_eq hv.fn g1, H.lvl_eq hv.fn g0, FlatM.val_eq ar ax hv gX] at gJ
    exact gJ
  · intro h
    exact ⟨_, _, _, H.lvl_spec hp1', H.lvl_spec (hv.down hp1'), FlatM.vl_spec ar ax hv hp1', h⟩

set_option maxHeartbeats 1600000 in
/-- **The index set at each higher position embeds into the one at `k₀`** when
conditions 1 and 3 hold as atoms in all the frames above `k₀`. -/
theorem idx_embed_chain (ar : H.Arith E num) {v : H.W} {L M : N} (hvL : H.IncSeq v (num L))
    (hlv : ∀ k a, H.App v k a → T.flat.Lv a) (hM : M ≤ L) (f x k₀ : N)
    (hflags : ∀ k : N, k₀ ≤ k → k + 5 + 1 ≤ M →
      T.flat.Tin ar f (k1T f (kwT x)) (num (k + 4)) v ∧
      T.flat.Tin ar f (k3T f (kwT x)) (num (k + 4)) v)
    {J₀ : H.W} (hJ₀ : T.IdxSet (H.lvl v (num (k₀ + 1))) (H.lvl v (num k₀))
      (T.flat.vl ar (num x) (num (k₀ + 1)) v) J₀) :
    ∀ i : N, k₀ + i + 5 ≤ M → ∀ J, T.IdxSet (H.lvl v (num (k₀ + i + 1))) (H.lvl v (num (k₀ + i)))
      (T.flat.vl ar (num x) (num (k₀ + i + 1)) v) J → H.Embeds146 J J₀ := by
  have hv : T.flat.Plc v := ⟨⟨_, hvL⟩, hlv⟩
  have hA := ar.def_Ad
  have hV := T.flat.def_vl ar
  have hO := T.flat.defOb
  have hE := T.flat.defEl
  have pos : ∀ a : N, a + 1 ≤ L → ∃ b, H.App v (num a) b := fun a ha => hvL.tot (ar.num_mem.mpr ha)
  have key := ar.num_ind (fun z => ∀ kp J, ar.Ad (num k₀) z kp →
      (∃ kq, ar.Ad kp (num 5) kq ∧ (kq ∈ num M ∨ kq = num M)) →
      T.IdxSetV ar (num x) v kp J → H.Embeds146 J J₀)
    (by unfold IdxSetV IdxSet CanEn Bij Embeds146; hdef) ?_ ?_
  · intro i hi J hJ
    refine key i (num (k₀ + i)) J (ar.ad_iff.mpr rfl) ⟨_, ar.ad_iff.mpr rfl, ar.num_le.mpr hi⟩ ?_
    exact (T.idxSetV_iff ar hv x (k₀ + i) (pos _ (le_trans ((ar.nf.le_iff _ _).mpr ⟨3, by ring⟩)
      (le_trans hi hM))) J).mpr hJ
  · intro kp J hkp ⟨kq, hkq, hle⟩ hJ
    rw [ar.ad_iff.mp hkp, add_zero] at hJ
    rw [ar.ad_iff.mp hkp, add_zero] at hkq
    rw [ar.ad_iff.mp hkq] at hle
    have hr := ar.num_le.mp hle
    have eqJ := T.idxSet_unique ((T.idxSetV_iff ar hv x k₀ (pos _ (le_trans
      ((ar.nf.le_iff _ _).mpr ⟨3, by ring⟩) (le_trans hr hM))) J).mp hJ) hJ₀
    rw [eqJ]
    exact embeds_of_bij (H.bij_idOn _)
  · intro i ih kp J hkp ⟨kq, hkq, hle⟩ hJ
    rw [ar.ad_iff.mp hkp] at hJ hkq
    rw [ar.ad_iff.mp hkq] at hle
    have hr : k₀ + (i + 1) + 5 ≤ M := ar.num_le.mp hle
    have hr1 : k₀ + i + 5 + 1 ≤ M := le_trans (le_of_eq (by ring)) hr
    have hr1L : k₀ + i + 5 + 1 ≤ L := le_trans hr1 hM
    have hJ1 := (T.idxSetV_iff ar hv x (k₀ + (i + 1)) (pos _ (le_trans
      ((ar.nf.le_iff _ _).mpr ⟨3, by ring⟩) (le_trans hr hM))) J).mp hJ
    rw [show k₀ + (i + 1) + 1 = k₀ + i + 2 by ring, show k₀ + (i + 1) = k₀ + i + 1 by ring] at hJ1
    have hp0 := pos (k₀ + i) (le_trans ((ar.nf.le_iff _ _).mpr ⟨5, by ring⟩) hr1L)
    obtain ⟨J', hJ'⟩ := T.idxSet_ex (hlv _ _ (H.lvl_spec hp0)) (H.lvl v (num (k₀ + i + 1)))
      (T.flat.vl ar (num x) (num (k₀ + i + 1)) v)
    have e1 : H.Embeds146 J' J₀ := ih (num (k₀ + i)) J' (ar.ad_iff.mpr rfl)
      ⟨_, ar.ad_iff.mpr rfl, ar.num_le.mpr (le_trans (ar.nf.le_add _ 1) hr1)⟩
      ((T.idxSetV_iff ar hv x (k₀ + i) (pos _ (le_trans ((ar.nf.le_iff _ _).mpr ⟨4, by ring⟩)
        hr1L)) J').mpr hJ')
    obtain ⟨g1, g3⟩ := hflags (k₀ + i) (ar.nf.le_add k₀ i) hr1
    exact (T.idx_slide' ar hv f x (k₀ + i) (pos _ hr1L) g1 g3 hJ1 hJ').trans e1

/-- **The bound for the index set.** In the setting of `fixed_at`, the index set of the members
of the value of `x` in the top frame embeds into the level of the ladder after
the top level of the frame. -/
theorem idx_bound (ar : H.Arith E num) {v : H.W} {L : N} (hvL : H.IncSeq v (num L))
    (hlv : ∀ k a, H.App v k a → T.flat.Lv a) {f x b₀ D : N} (hL : b₀ + (D + 4) + 1 ≤ L)
    (hflag : ∀ j : N, j ≤ D → T.flat.Ph1 (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + j))))))) (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + j)))))) (H.lvl v (H.suc (H.suc (num (b₀ + j))))) (H.lvl v (H.suc (num (b₀ + j)))) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc (num (b₀ + j)))))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + j)))) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc (num (b₀ + j)))) v) ∧
      T.flat.Ph3 (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + j))))))) (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + j)))))) (H.lvl v (H.suc (H.suc (num (b₀ + j))))) (H.lvl v (H.suc (num (b₀ + j)))) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc (num (b₀ + j)))))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + j)))) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc (num (b₀ + j)))) v))
    (hfree : ¬ T.PathLev (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))) (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D))))), (H.lvl v (H.suc (num (b₀ + D))))]) 2)
      (H.chainSet (H.chainL [(H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D))))))), (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + D)))))), (H.lvl v (H.suc (H.suc (num (b₀ + D))))), (H.lvl v (H.suc (num (b₀ + D))))]) 3) (H.lvl v (H.suc (H.suc (num (b₀ + D))))) (H.lvl v (H.suc (num (b₀ + D)))) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + D)))) v) (H.lvl v (num (b₀ + 1))))
    {J : H.W} (hJ : T.IdxSet (H.lvl v (H.suc (H.suc (num (b₀ + D))))) (H.lvl v (H.suc (num (b₀ + D)))) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + D)))) v) J) :
    ∃ L', H.App T.Λ (H.suc (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D)))))))) L' ∧ H.Embeds146 J L' := by
  have ax := T.flat_ax
  have hv : T.flat.Plc v := ⟨⟨_, hvL⟩, hlv⟩
  have hp4 : ∃ b, H.App v (H.suc (H.suc (H.suc (H.suc (num (b₀ + D)))))) b := by
    have h := hvL.tot (ar.num_mem.mpr (le_trans (le_of_eq
      (show b₀ + D + 4 + 1 = b₀ + (D + 4) + 1 by ring)) hL))
    rw [num_add4 ar (b₀ + D)] at h
    exact h
  have hp3 := hv.down hp4
  have hp2 := hv.down hp3
  have hp1 := hv.down hp2
  have l43 := FlatM.plc_lt hv hp3 hp4
  have l32 := FlatM.plc_lt hv hp2 hp3
  have l21 := FlatM.plc_lt hv hp1 hp2
  have q2 : T.Proper (H.lvl v (H.suc (H.suc (num (b₀ + D))))) := l21.1
  have q1 : T.Proper (H.lvl v (H.suc (num (b₀ + D)))) := hv.lv _ _ (H.lvl_spec hp1)
  have ht := T.chain4_ok l43.1 l43.2.1 l43.2.2 l32.2.1 l32.2.2 l21.2.1 l21.2.2
  have hX : (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + D)))) v) ∈ T.Tp (H.lvl v (H.suc (H.suc (num (b₀ + D))))) := (T.flat_ob' q2).mp (FlatM.vl_ob ar ax hv hp2)
  obtain ⟨S, hS⟩ := T.exists_lSup ht (i := 2) (by omega) hX
  have fix := T.fixed_at ar hvL hlv (f := f) (x := x) (b₀ := b₀) (D := D) (S := S) hL hflag hS
    hfree
  obtain ⟨Y, e, hY, hC⟩ := hJ
  obtain ⟨L', jj, hL', hjf, hjt, hji⟩ := T.fix_inj_chain (Y := Y) ht hS.1.1 hS.1.2.1.1
    (fun y hy => by
      obtain ⟨hyO, hyE⟩ := (hY y).mp hy
      have hyT := (T.flat_ob' q1).mp hyO
      exact ⟨hyT, (T.suppP_iff ht (i := 3) (by omega)).mp (fix y hyT (T.flat_el.mp hyE))⟩)
  obtain ⟨Y2, hY2⟩ := H.sep' L' (fun c => ∃ y, y ∈ Y ∧ H.App jj y c) (by hdef)
  have hg : H.Bij (H.mkFun Y (fun y c => H.App jj y c) (by hdef)
      (fun y _ c c' h h' => hjf.2 _ _ _ h h')) Y Y2 := by
    refine ⟨H.isFun_mkFun, fun y => ⟨fun hy => ?_, fun ⟨c, h⟩ => (H.app_mkFun.mp h).1⟩,
      fun c => ⟨fun hc => ?_, fun ⟨y, h⟩ => ?_⟩,
      fun y y' c h h' => hji _ _ _ (H.app_mkFun.mp h).2 (H.app_mkFun.mp h').2⟩
    · obtain ⟨c, hc, -⟩ := hjt y hy
      exact ⟨c, H.app_mkFun.mpr ⟨hy, hc⟩⟩
    · obtain ⟨-, y, hy, hyc⟩ := (hY2 c).mp hc
      exact ⟨y, H.app_mkFun.mpr ⟨hy, hyc⟩⟩
    · obtain ⟨hy, hyc⟩ := H.app_mkFun.mp h
      obtain ⟨c', hc', hcL⟩ := hjt y hy
      rw [hjf.2 _ _ _ hyc hc']
      exact (hY2 c').mpr ⟨hcL, y, hy, hc'⟩
  have sub : H.Embeds146 Y L' := by
    obtain ⟨g, h, hd, hr, hi⟩ := embeds_of_bij hg
    exact ⟨g,h,hd,fun b hb => ((hY2 b).mp (hr b hb)).1,hi⟩
  exact ⟨L',hL',(embeds_of_bij hC.1).trans sub⟩

/-- The same, with the positions as numbers and the conditions as atoms. -/
theorem idx_bound' (ar : H.Arith E num) {v : H.W} {L : N} (hvL : H.IncSeq v (num L))
    (hlv : ∀ k a, H.App v k a → T.flat.Lv a) {f x b₀ D : N} (hL : b₀ + (D + 5) + 1 ≤ L)
    (hflag : ∀ j : N, j ≤ D → T.flat.Tin ar f (k1T f (kwT x)) (num (b₀ + j + 4)) v ∧
      T.flat.Tin ar f (k3T f (kwT x)) (num (b₀ + j + 4)) v)
    (hfree : ¬ T.MarkV ar v x (b₀ + D) (b₀ + 1)) {J : H.W}
    (hJ : T.IdxSet (H.lvl v (num (b₀ + D + 2))) (H.lvl v (num (b₀ + D + 1)))
      (T.flat.vl ar (num x) (num (b₀ + D + 2)) v) J) :
    ∃ L', H.App T.Λ (H.suc (H.lvl v (num (b₀ + D + 4)))) L' ∧
      H.Embeds146 J L' := by
  have ax := T.flat_ax
  have hv : T.flat.Plc v := ⟨⟨_, hvL⟩, hlv⟩
  have hfl : ∀ j : N, j ≤ D → T.flat.Ph1 (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + j))))))) (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + j)))))) (H.lvl v (H.suc (H.suc (num (b₀ + j))))) (H.lvl v (H.suc (num (b₀ + j)))) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc (num (b₀ + j)))))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + j)))) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc (num (b₀ + j)))) v) ∧
      T.flat.Ph3 (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + j))))))) (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + j)))))) (H.lvl v (H.suc (H.suc (num (b₀ + j))))) (H.lvl v (H.suc (num (b₀ + j)))) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc (num (b₀ + j)))))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + j)))) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc (num (b₀ + j)))) v) := fun j hj => by
    obtain ⟨c, hc⟩ := (ar.nf.le_iff _ _).mp hj
    have hp5 : ∃ b, H.App v (H.suc (H.suc (H.suc (H.suc (H.suc (num (b₀ + j))))))) b := by
      have h := hvL.tot (i := num (b₀ + j + 5)) (ar.num_mem.mpr (le_trans
        ((ar.nf.le_iff _ _).mpr ⟨c, by rw [← hc]; ring⟩) hL))
      rw [show b₀ + j + 5 = b₀ + j + 4 + 1 by ring, ar.iso.succ, num_add4 ar (b₀ + j)] at h
      exact h
    obtain ⟨h1, h3⟩ := hflag j hj
    rw [num_add4 ar (b₀ + j)] at h1 h3
    exact ⟨(FlatM.tin_k1 ar ax hv f x hp5).mp h1, (FlatM.tin_k3 ar ax hv f x hp5).mp h3⟩
  have hfree' := (T.markV_iff ar v x (b₀ + D) (b₀ + 1) (kb := num (b₀ + D)) rfl).not.mp hfree
  rw [num_add2 ar (b₀ + D), ar.iso.succ (b₀ + D)] at hJ
  rw [num_add4 ar (b₀ + D)]
  exact T.idx_bound ar hvL hlv (le_trans ((ar.nf.le_iff _ _).mpr ⟨1, by ring⟩) hL) hfl hfree' hJ

/-- **The graph of the singleton map at a position**, with the conditions as atoms. -/
theorem sg_at' (ar : H.Arith E num) {v : H.W} {L : N} (hvL : H.IncSeq v (num L))
    (hlv : ∀ k a, H.App v k a → T.flat.Lv a) {f x b₀ D : N} (hL : b₀ + (D + 6) + 1 ≤ L)
    (hflag : ∀ j : N, j ≤ D + 1 → T.flat.Tin ar f (k1T f (kwT x)) (num (b₀ + j + 4)) v ∧
      T.flat.Tin ar f (k3T f (kwT x)) (num (b₀ + j + 4)) v)
    (hfreeU : ¬ T.MarkV ar v x (b₀ + (D + 1)) (b₀ + 1))
    (hfreeL : ¬ T.MarkV ar v x (b₀ + D) (b₀ + 1)) :
    ∃ y', T.flat.Tn 22 y' (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + (D + 1))))) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc (num (b₀ + (D + 1))))) v) (H.suc (H.suc (H.suc (H.suc (num (b₀ + (D + 1))))))) v := by
  have ax := T.flat_ax
  have hv : T.flat.Plc v := ⟨⟨_, hvL⟩, hlv⟩
  have hp5 : ∀ j : N, j ≤ D + 1 → ∃ b, H.App v (H.suc (H.suc (H.suc (H.suc (H.suc (num (b₀ + j))))))) b := fun j hj => by
    obtain ⟨c, hc⟩ := (ar.nf.le_iff _ _).mp hj
    have h := hvL.tot (i := num (b₀ + j + 5)) (ar.num_mem.mpr (le_trans
      ((ar.nf.le_iff _ _).mpr ⟨c, by
        rw [show b₀ + (D + 6) + 1 = b₀ + (D + 1) + 6 by ring, ← hc]; ring⟩) hL))
    rw [show b₀ + j + 5 = b₀ + j + 4 + 1 by ring, ar.iso.succ, num_add4 ar (b₀ + j)] at h
    exact h
  have hfl : ∀ j : N, j ≤ D + 1 → T.flat.Ph1 (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + j))))))) (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + j)))))) (H.lvl v (H.suc (H.suc (num (b₀ + j))))) (H.lvl v (H.suc (num (b₀ + j)))) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc (num (b₀ + j)))))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + j)))) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc (num (b₀ + j)))) v) ∧
      T.flat.Ph3 (H.lvl v (H.suc (H.suc (H.suc (H.suc (num (b₀ + j))))))) (H.lvl v (H.suc (H.suc (H.suc (num (b₀ + j)))))) (H.lvl v (H.suc (H.suc (num (b₀ + j))))) (H.lvl v (H.suc (num (b₀ + j)))) (T.flat.vl ar (num (f)) (H.suc (H.suc (H.suc (H.suc (num (b₀ + j)))))) v) (T.flat.vl ar (num (x)) (H.suc (H.suc (num (b₀ + j)))) v) (T.flat.vl ar (num (usT x)) (H.suc (H.suc (num (b₀ + j)))) v) := fun j hj => by
    obtain ⟨h1, h3⟩ := hflag j hj
    rw [num_add4 ar (b₀ + j)] at h1 h3
    exact ⟨(FlatM.tin_k1 ar ax hv f x (hp5 j hj)).mp h1,
      (FlatM.tin_k3 ar ax hv f x (hp5 j hj)).mp h3⟩
  exact T.sg_at ar hvL hlv (le_trans ((ar.nf.le_iff _ _).mpr ⟨1, by ring⟩) hL) hfl
    ((T.markV_iff ar v x (b₀ + (D + 1)) (b₀ + 1) (kb := num (b₀ + (D + 1))) rfl).not.mp hfreeU)
    ((T.markV_iff ar v x (b₀ + D) (b₀ + 1) (kb := num (b₀ + D)) rfl).not.mp hfreeL)

end Tower

end Host
