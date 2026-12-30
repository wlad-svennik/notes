import TowerCantorDefs

set_option autoImplicit false

/-!
# The clauses for the Axiom of Cantorian Sets from a prepared class of levels

In a host with a tower `T` whose ladder is the canonical one, for the colourings of
`TowerCantorDefs.lean`.

* `mark_free`: a marker bit cannot be true on a class of levels that has increasing sequences
  of every length below a window (the levels on the paths of a support are finitely many).
* `Homog`, `sound_hom`: from the classes of `Host.Prep` for the colour `ColQ` and the table
  `TabQ`, a sequence `e` of levels on which every atom below `q` is decided, the atoms have the
  same truth in all placements from the class, no marker is on a path, and the admitted indices
  agree at the two positions of the clause.
* **`cantor_sound_gen`**: then the truth assignment of `e` satisfies the instances below `q`
  of N and of the clauses for the Axiom of Cantorian Sets (`KSat`).
-/

namespace Host

variable {H : Host}
variable {N : Type} [CommSemiring N] [PartialOrder N] {E : N → N} {num : N → H.W}

namespace Tower

variable (T : Tower H)

/-- `MarkV` with any level in place of the marker. -/
def MarkF (ar : H.Arith E num) (v : H.W) (x k : N) (z : H.W) : Prop :=
  T.PathLev (H.lvl v (num (k + 4)))
    (H.chainSet (H.chainL [H.lvl v (num (k + 4)), H.lvl v (num (k + 3)), H.lvl v (num (k + 2)),
      H.lvl v (num (k + 1))]) 2)
    (H.chainSet (H.chainL [H.lvl v (num (k + 4)), H.lvl v (num (k + 3)), H.lvl v (num (k + 2)),
      H.lvl v (num (k + 1))]) 3)
    (H.lvl v (num (k + 2))) (H.lvl v (num (k + 1))) (T.flat.vl ar (num x) (num (k + 2)) v) z

theorem markV_eq (ar : H.Arith E num) (v : H.W) (x k m : N) :
    T.MarkV ar v x k m ↔ T.MarkF ar v x k (H.lvl v (num m)) := Iff.rfl

theorem markF_fin (ar : H.Arith E num) (v : H.W) (x k : N) :
    ∃ Q, H.Fin Q ∧ ∀ z, T.MarkF ar v x k z → z ∈ Q := T.pathLev_fin _ _ _ _ _ _

section loc

variable (ar : H.Arith E num) {w sg : H.W} {m₀ W : N} (hsgW : H.IncSeq sg (num W))
  (hseg : ∀ j : N, j + 1 ≤ W → ∀ b, H.App w (num (m₀ + j)) b ↔ H.App sg (num j) b)
include ar hsgW hseg

omit T in
theorem lvl_loc (hw : H.IsFun w) (j : N) (hj : j + 1 ≤ W) :
    H.lvl w (num (m₀ + j)) = H.lvl sg (num j) := by
  obtain ⟨b, hb⟩ := hsgW.tot (ar.num_mem.mpr hj)
  rw [← H.lvl_eq hsgW.1.1 hb, ← H.lvl_eq hw ((hseg j hj b).mpr hb)]

theorem vl_loc (hw : T.flat.Plc w) (hlv : ∀ k a, H.App sg k a → T.flat.Lv a) (t k : N)
    (h1 : 5 * t + 5 ≤ k) (h2 : k + (5 * t + 5) + 1 ≤ W) :
    T.flat.vl ar (num t) (num (m₀ + k)) w = T.flat.vl ar (num t) (num k) sg := by
  have ax := T.flat_ax
  have hsg : T.flat.Plc sg := ⟨⟨_, hsgW⟩, hlv⟩
  have hpos : ∃ b, H.App sg (num k) b := hsgW.tot (ar.num_mem.mpr
    (le_trans ((ar.nf.le_iff _ _).mpr ⟨5 * t + 5, by ring⟩) h2))
  exact (FlatM.val_eq ar ax hw ((FlatM.loc ar hseg t (num (m₀ + k)) (num k) _
    ⟨k, h1, h2, rfl, rfl⟩).mpr (FlatM.vl_spec ar ax hsg hpos))).symm

/-- **Locality of `MarkF`.** -/
theorem markF_loc (hw : T.flat.Plc w) (hlv : ∀ k a, H.App sg k a → T.flat.Lv a) (x k : N)
    (z : H.W) (hk : k + 4 + 1 ≤ W) (h1 : 5 * x + 5 ≤ k + 2) (h2 : k + 2 + (5 * x + 5) + 1 ≤ W) :
    T.MarkF ar w x (m₀ + k) z ↔ T.MarkF ar sg x k z := by
  unfold MarkF
  rw [show m₀ + k + 4 = m₀ + (k + 4) by ring, show m₀ + k + 3 = m₀ + (k + 3) by ring,
    show m₀ + k + 2 = m₀ + (k + 2) by ring, show m₀ + k + 1 = m₀ + (k + 1) by ring,
    lvl_loc ar hsgW hseg hw.fn (k + 4) hk,
    lvl_loc ar hsgW hseg hw.fn (k + 3) (le_trans ((ar.nf.le_iff _ _).mpr ⟨1, by ring⟩) hk),
    lvl_loc ar hsgW hseg hw.fn (k + 2) (le_trans ((ar.nf.le_iff _ _).mpr ⟨2, by ring⟩) hk),
    lvl_loc ar hsgW hseg hw.fn (k + 1) (le_trans ((ar.nf.le_iff _ _).mpr ⟨3, by ring⟩) hk),
    T.vl_loc ar hsgW hseg hw hlv x (k + 2) h1 h2]

end loc

/-- **A marker bit cannot be true on a class that has long sequences below a window.** -/
theorem mark_free (ar : H.Arith E num) {tw : H.W} {W : N} (htw : H.IncSeq tw (num W))
    (hlv : ∀ k a, H.App tw k a → T.flat.Lv a) (κ x : N) (hκ : κ + 4 + 1 ≤ W)
    (h1 : 5 * x + 5 ≤ κ + 2) (h2 : κ + 2 + (5 * x + 5) + 1 ≤ W)
    {A : H.W → Prop} (hAon : ∀ m, A m → H.On m) (hAlv : ∀ m, A m → T.flat.Lv m)
    (hAlt : ∀ m, A m → ∀ j y, H.App tw j y → m ∈ y)
    (hlow : ∀ k : N, ∃ s, H.IncSeq s (num k) ∧ ∀ i a, H.App s i a → A a)
    (hall : ∀ m, A m → ∀ sm, H.IncSeq sm (num (1 + W)) → (∀ b, H.App sm (num 0) b ↔ b = m) →
      (∀ j : N, j + 1 ≤ W → ∀ b, H.App sm (num (1 + j)) b ↔ H.App tw (num j) b) →
      T.MarkV ar sm x (1 + κ) 0) : False := by
  have claim : ∀ m, A m → T.MarkF ar tw x κ m := fun m hm => by
    obtain ⟨s1, hs1, hs1v⟩ := H.exists_seq1 ar (hAon m hm)
    obtain ⟨sm, hsm, hsm1, hsm2, hsm3⟩ := H.exists_concat ar hs1 htw
      (fun i j a y ha hy => by
        rw [((hs1v i a).mp ha).2]
        exact hAlt m hm j y hy)
    have h0 : ∀ b, H.App sm (num 0) b ↔ b = m := fun b => by
      rw [hsm1 0 (le_of_eq (zero_add 1)) b, hs1v]
      exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    have hmk := hall m hm sm hsm h0 hsm2
    have hlvm : ∀ k a, H.App sm k a → T.flat.Lv a := fun k a hka => by
      rcases hsm3 k a hka with ⟨i', h⟩ | ⟨j', h⟩
      · rw [((hs1v i' a).mp h).2]
        exact hAlv m hm
      · exact hlv j' a h
    have hvm : T.flat.Plc sm := ⟨⟨_, hsm⟩, hlvm⟩
    have e0 : m = H.lvl sm (num 0) := H.lvl_eq hvm.fn ((h0 m).mpr rfl)
    rw [e0]
    exact (T.markF_loc ar htw hsm2 hvm hlv x κ _ hκ h1 h2).mp ((T.markV_eq ar sm x (1 + κ) 0).mp hmk)
  obtain ⟨Q, hQf, hQ⟩ := T.markF_fin ar tw x κ
  obtain ⟨k, hk⟩ := H.fin_no_long ar hQf
  obtain ⟨s, hs, hsv⟩ := hlow k
  exact hk s hs fun i a hia => hQ a (claim a (hsv i a hia))

/-! ### The colour and the table for the bound `q` and the radius `R` -/

/-- The colour of a set of `2R + 3` levels. -/
def ColQ (ar : H.Arith E num) (q R : N) (B c : H.W) : Prop :=
  T.ColK ar (num q) (num (R + R + 3)) (num R) (num (R + 4)) (num (R + 3)) (num (R + 2))
    (num (R + 1)) (num R) (num 0) B c

/-- The table of the indices of a set of `2R + 3` levels. -/
def TabQ (ar : H.Arith E num) (q R : N) (B c : H.W) : Prop :=
  T.IdxTab ar (H.prod (num q) (num q)) (num (R + R + 3)) (num R) (num (R + 1)) B c

theorem def_colQ (ar : H.Arith E num) (q R : N) : Def2 H (T.ColQ ar q R) := by
  have hdt := T.flat.def_tr ar
  have hdi := H.def_incSeq
  have hMU := T.def_markAt ar (num (R + 4)) (num (R + 3)) (num (R + 2)) (num (R + 1)) (num 0)
  have hML := T.def_markAt ar (num (R + 3)) (num (R + 2)) (num (R + 1)) (num R) (num 0)
  show Def2 H (fun B c => ∃ a bu bl, c = H.op a (H.op bu bl) ∧
    (∀ i, i ∈ a ↔ i ∈ num q ∧ ∃ s, H.IncSeq s (num (R + R + 3)) ∧
      (∀ z, z ∈ B ↔ ∃ j, H.App s j z) ∧ T.flat.Tr ar i (num R) s) ∧
    (∀ x, x ∈ bu ↔ x ∈ num q ∧ ∃ s, H.IncSeq s (num (R + R + 3)) ∧
      (∀ z, z ∈ B ↔ ∃ j, H.App s j z) ∧
      T.MarkAt ar (num (R + 4)) (num (R + 3)) (num (R + 2)) (num (R + 1)) (num 0) s x) ∧
    (∀ x, x ∈ bl ↔ x ∈ num q ∧ ∃ s, H.IncSeq s (num (R + R + 3)) ∧
      (∀ z, z ∈ B ↔ ∃ j, H.App s j z) ∧
      T.MarkAt ar (num (R + 3)) (num (R + 2)) (num (R + 1)) (num R) (num 0) s x))
  hdef

theorem def_tabQ (ar : H.Arith E num) (q R : N) : Def2 H (T.TabQ ar q R) := by
  have hdi := H.def_incSeq
  have hIP := T.def_idxAtP ar (num R) (num (R + 1))
  unfold TabQ IdxTab
  hdef

theorem colQ_fun (ar : H.Arith E num) {q R : N} {B c c' : H.W} (h : T.ColQ ar q R B c)
    (h' : T.ColQ ar q R B c') : c = c' := by
  obtain ⟨a, bu, bl, rfl, ha, hbu, hbl⟩ := h
  obtain ⟨a', bu', bl', rfl, ha', hbu', hbl'⟩ := h'
  rw [H.ext' fun i => (ha i).trans (ha' i).symm, H.ext' fun i => (hbu i).trans (hbu' i).symm,
    H.ext' fun i => (hbl i).trans (hbl' i).symm]

theorem colQ_ex (ar : H.Arith E num) (q R : N) {C : H.W} (hC : H.Closed C) (B : H.W) :
    ∃ c, c ∈ C ∧ T.ColQ ar q R B c := by
  have hdt := T.flat.def_tr ar
  have hdi := H.def_incSeq
  have hMU := T.def_markAt ar (num (R + 4)) (num (R + 3)) (num (R + 2)) (num (R + 1)) (num 0)
  have hML := T.def_markAt ar (num (R + 3)) (num (R + 2)) (num (R + 1)) (num R) (num 0)
  have hqC : num q ∈ C := hC.nat_mem (ar.num_om q)
  have hP1 : Def1 H (fun i => ∃ s, H.IncSeq s (num (R + R + 3)) ∧
      (∀ z, z ∈ B ↔ ∃ j, H.App s j z) ∧ T.flat.Tr ar i (num R) s) := by hdef
  have hP2 : Def1 H (fun x => ∃ s, H.IncSeq s (num (R + R + 3)) ∧
      (∀ z, z ∈ B ↔ ∃ j, H.App s j z) ∧
      T.MarkAt ar (num (R + 4)) (num (R + 3)) (num (R + 2)) (num (R + 1)) (num 0) s x) := by hdef
  have hP3 : Def1 H (fun x => ∃ s, H.IncSeq s (num (R + R + 3)) ∧
      (∀ z, z ∈ B ↔ ∃ j, H.App s j z) ∧
      T.MarkAt ar (num (R + 3)) (num (R + 2)) (num (R + 1)) (num R) (num 0) s x) := by hdef
  exact ⟨H.op (H.sepS (num q) _ hP1) (H.op (H.sepS (num q) _ hP2) (H.sepS (num q) _ hP3)),
    hC.op_mem (hC.sepS_mem hqC _ hP1) (hC.op_mem (hC.sepS_mem hqC _ hP2) (hC.sepS_mem hqC _ hP3)),
    _, _, _, rfl, fun i => H.mem_sepS, fun x => H.mem_sepS, fun x => H.mem_sepS⟩

theorem colQ_spec (ar : H.Arith E num) {q R R2 : N} (hR : R = R2 + 1 + 1) {sg : H.W}
    (hsg : H.IncSeq sg (num (R + R + 3))) (hlv : ∀ k a, H.App sg k a → T.flat.Lv a)
    {a bu bl : H.W} (h : T.ColQ ar q R (H.ran sg) (H.op a (H.op bu bl))) :
    (∀ i : N, i + 1 ≤ q → (num i ∈ a ↔ T.flat.Tr ar (num i) (num R) sg)) ∧
    (∀ x : N, x + 1 ≤ q → (num x ∈ bu ↔ T.MarkV ar sg x R 0)) ∧
    (∀ x : N, x + 1 ≤ q → (num x ∈ bl ↔ T.MarkV ar sg x (R2 + 1) 0)) := by
  obtain ⟨a', bu', bl', e1, ha, hbu, hbl⟩ := h
  obtain ⟨e2, e3⟩ := H.op_inj e1
  obtain ⟨e4, e5⟩ := H.op_inj e3
  rw [← e2] at ha
  rw [← e4] at hbu
  rw [← e5] at hbl
  have same : ∀ s, H.IncSeq s (num (R + R + 3)) → (∀ z, z ∈ H.ran sg ↔ ∃ j, H.App s j z) →
      s = sg := fun s hs hran => H.incSeq_ext ar hs hsg fun z => (hran z).symm.trans H.mem_ran
  have b0 : (0 : N) + 1 ≤ R + R + 3 := (ar.nf.le_iff _ _).mpr ⟨R + R + 2, by ring⟩
  refine ⟨fun i hi => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [ha]
    constructor
    · rintro ⟨-, s, hs, hran, htr⟩
      rw [← same s hs hran]
      exact htr
    · exact fun htr => ⟨ar.num_mem.mpr hi, sg, hsg, fun z => H.mem_ran, htr⟩
  · rw [hbu, ← T.markAt_iff ar hsg hlv x R 0 ((ar.nf.le_iff _ _).mpr ⟨R2, by rw [hR]; ring⟩) b0]
    constructor
    · rintro ⟨-, s, hs, hran, hm⟩
      rw [← same s hs hran]
      exact hm
    · exact fun hm => ⟨ar.num_mem.mpr hx, sg, hsg, fun z => H.mem_ran, hm⟩
  · have hm := T.markAt_iff ar hsg hlv x (R2 + 1) 0
      ((ar.nf.le_iff _ _).mpr ⟨R2 + 1, by rw [hR]; ring⟩) b0
    rw [show R2 + 1 + 4 = R + 3 by rw [hR]; ring, show R2 + 1 + 3 = R + 2 by rw [hR]; ring,
      show R2 + 1 + 2 = R + 1 by rw [hR]; ring, show R2 + 1 + 1 = R from hR.symm] at hm
    rw [hbl, ← hm]
    constructor
    · rintro ⟨-, s, hs, hran, hm'⟩
      rw [← same s hs hran]
      exact hm'
    · exact fun hm' => ⟨ar.num_mem.mpr hx, sg, hsg, fun z => H.mem_ran, hm'⟩

theorem tabQ_fun (ar : H.Arith E num) {q R : N} {B c c' : H.W} (h : T.TabQ ar q R B c)
    (h' : T.TabQ ar q R B c') : c = c' :=
  fun_ext' h.1 h'.1 fun k j => (h.2 k j).trans (h'.2 k j).symm

theorem idxAt_fun (ar : H.Arith E num) {k0 k1 s tn xn j j' : H.W} (hs : H.IsFun s)
    (h : T.IdxAt ar k0 k1 s tn xn j) (h' : T.IdxAt ar k0 k1 s tn xn j') : j = j' := by
  obtain ⟨a0, a1, X, c, g0, g1, gX, gc, gi⟩ := h
  obtain ⟨a0', a1', X', c', g0', g1', gX', gc', gi'⟩ := h'
  rw [← hs.2 _ _ _ g0 g0', ← hs.2 _ _ _ g1 g1', ← FlatM.val_fun ar hs _ _ _ _ gX gX',
    ← FlatM.val_fun ar hs _ _ _ _ gc gc'] at gi'
  exact T.idxOf_fun gi gi'

theorem tabQ_ex (ar : H.Arith E num) (q R : N) (B : H.W) : ∃ c, T.TabQ ar q R B c := by
  have hIP := T.def_idxAtP ar (num R) (num (R + 1))
  have hdi := H.def_incSeq
  have hfun : ∀ k ∈ H.prod (num q) (num q), ∀ j j',
      (∃ s, H.IncSeq s (num (R + R + 3)) ∧ (∀ z, z ∈ B ↔ ∃ i, H.App s i z) ∧
        T.IdxAtP ar (num R) (num (R + 1)) k s j) →
      (∃ s, H.IncSeq s (num (R + R + 3)) ∧ (∀ z, z ∈ B ↔ ∃ i, H.App s i z) ∧
        T.IdxAtP ar (num R) (num (R + 1)) k s j') → j = j' := by
    rintro k - j j' ⟨s, hs, hran, tn, xn, rfl, h⟩ ⟨s', hs', hran', tn', xn', e, h'⟩
    obtain ⟨e1, e2⟩ := H.op_inj e
    rw [← e1, ← e2] at h'
    have es : s' = s := H.incSeq_ext ar hs' hs fun z => (hran' z).symm.trans (hran z)
    rw [es] at h'
    exact T.idxAt_fun ar hs.1.1 h h'
  exact ⟨H.mkFun (H.prod (num q) (num q)) _ (by hdef) hfun, H.isFun_mkFun,
    fun k j => H.app_mkFun⟩

theorem tabQ_spec (ar : H.Arith E num) {q R : N} {sg c : H.W}
    (hsg : H.IncSeq sg (num (R + R + 3))) (hlv : ∀ k a, H.App sg k a → T.flat.Lv a)
    (h : T.TabQ ar q R (H.ran sg) c) (t x : N) (ht : t + 1 ≤ q) (hx : x + 1 ≤ q) (j : H.W) :
    H.App c (H.op (num t) (num x)) j ↔ T.IdxOf (H.lvl sg (num (R + 1))) (H.lvl sg (num R))
      (T.flat.vl ar (num x) (num (R + 1)) sg) (T.flat.vl ar (num t) (num R) sg) j := by
  have ax := T.flat_ax
  have hs : T.flat.Plc sg := ⟨⟨_, hsg⟩, hlv⟩
  have p0 : ∃ b, H.App sg (num R) b :=
    hsg.tot (ar.num_mem.mpr ((ar.nf.le_iff _ _).mpr ⟨R + 2, by ring⟩))
  have p1 : ∃ b, H.App sg (num (R + 1)) b :=
    hsg.tot (ar.num_mem.mpr ((ar.nf.le_iff _ _).mpr ⟨R + 1, by ring⟩))
  rw [h.2]
  constructor
  · rintro ⟨-, s, hs', hran, tn, xn, e, a0, a1, X, cc, g0, g1, gX, gc, gi⟩
    obtain ⟨e1, e2⟩ := H.op_inj e
    rw [← e2] at gX
    rw [← e1] at gc
    have es : s = sg := H.incSeq_ext ar hs' hsg fun z => (hran z).symm.trans H.mem_ran
    rw [es] at g0 g1 gX gc
    rw [H.lvl_eq hs.fn g0, H.lvl_eq hs.fn g1, FlatM.val_eq ar ax hs gX,
      FlatM.val_eq ar ax hs gc] at gi
    exact gi
  · intro hi
    exact ⟨H.op_mem_prod.mpr ⟨ar.num_mem.mpr ht, ar.num_mem.mpr hx⟩, sg, hsg,
      fun z => H.mem_ran, num t, num x, rfl, _, _, _, _, H.lvl_spec p0, H.lvl_spec p1,
      FlatM.vl_spec ar ax hs p1, FlatM.vl_spec ar ax hs p0, hi⟩

/-! ### The homogeneous sequence -/

/-- The facts about a sequence `e` of levels that the proof of the clauses uses. -/
structure Homog (ar : H.Arith E num) (q R R2 : N) (A₁ A₂ : H.W → Prop) (u₀ e zz : H.W) :
    Prop where
  sub : ∀ a, A₁ a → a ∈ T.d ∧ a ≠ H.emp
  base : A₁ u₀
  low : ∀ k : N, ∃ s, H.IncSeq s (num k) ∧ ∀ i a, H.App s i a → A₁ a ∧ a ∈ u₀
  up : ∀ a, A₂ a → A₁ a ∧ u₀ ∈ a
  he : H.IncSeq e (num (R + R + 5 + R + 1))
  heA : ∀ i a, H.App e i a → A₂ a
  hzA : ∀ j y, H.App zz j y → A₂ y
  hez : ∀ i a, H.App e i a → ∀ j y, H.App zz j y → a ∈ y
  dec : ∀ i : N, i + 1 ≤ q →
    T.flat.AllT ar e (num i) (num R) ∨ T.flat.AllF ar e (num i) (num R)
  tin : ∀ t t' : N, aIn t t' + 1 ≤ q → T.flat.AllT ar e (num (aIn t t')) (num R) →
    ∀ w L pos, H.GoodP num A₁ zz w L → R ≤ pos → pos + R + 1 ≤ L →
      T.flat.Tin ar t t' (num pos) w
  free : ∀ x : N, x + 1 ≤ q → ∀ w L m₀, H.GoodP num A₁ zz w L → m₀ + (R + R + 3) ≤ L →
    ¬ T.MarkV ar w x (m₀ + R) m₀ ∧ ¬ T.MarkV ar w x (m₀ + (R2 + 1)) m₀
  idx : ∀ t x : N, t + 1 ≤ q → x + 1 ≤ q → ∀ j,
    T.IdxOf (H.lvl e (num (R + R + 2))) (H.lvl e (num (R + R + 1)))
      (T.flat.vl ar (num x) (num (R + R + 2)) e) (T.flat.vl ar (num t) (num (R + R + 1)) e) j →
    H.Cap (H.prod (num q) (num q)) u₀ (H.op (H.op (num t) (num x)) j) →
    T.IdxOf (H.lvl e (num (R + R + 1))) (H.lvl e (num (R + R)))
      (T.flat.vl ar (num x) (num (R + R + 1)) e) (T.flat.vl ar (num t) (num (R + R)) e) j

set_option maxHeartbeats 6400000 in
/-- **The homogeneous sequence**, from the classes of `Host.Prep` for the colour `ColQ` and the
table `TabQ`. -/
theorem sound_hom (ar : H.Arith E num) {q R R2 : N} (hR : R = R2 + 1 + 1)
    (hrad : ∀ i : N, i + 1 ≤ q → 5 * i + 6 ≤ R) {C : H.W} (hC : H.Closed C)
    (hprep : ∀ col I, H.IsFun col → H.IsFun I → ∃ (A₁ A₂ : H.W → Prop) (u₀ : H.W),
      H.Prep T.d (num (R + R + 3)) C col I (H.Cap (H.prod (num q) (num q))) A₁ A₂ u₀) :
    ∃ (A₁ A₂ : H.W → Prop) (u₀ e zz : H.W), T.Homog ar q R R2 A₁ A₂ u₀ e zz := by
  have ax := T.flat_ax
  have hcD := T.def_colQ ar q R
  have htD := T.def_tabQ ar q R
  obtain ⟨A, hA⟩ := H.exists_finSubsets ar T.d (R + R + 3)
  obtain ⟨col, hcoldef⟩ : ∃ col, col = H.mkFun A (fun B c => T.ColQ ar q R B c) hcD
      (fun B _ c c' h h' => T.colQ_fun ar h h') := ⟨_, rfl⟩
  obtain ⟨I, hIdef⟩ : ∃ I, I = H.mkFun A (fun B c => T.TabQ ar q R B c) htD
      (fun B _ c c' h h' => T.tabQ_fun ar h h') := ⟨_, rfl⟩
  have happ : ∀ B c, H.App col B c ↔ B ∈ A ∧ T.ColQ ar q R B c := fun B c => by
    rw [hcoldef]
    exact H.app_mkFun
  have happI : ∀ B c, H.App I B c ↔ B ∈ A ∧ T.TabQ ar q R B c := fun B c => by
    rw [hIdef]
    exact H.app_mkFun
  obtain ⟨A₁, A₂, u₀, P⟩ := hprep col I (by rw [hcoldef]; exact H.isFun_mkFun)
    (by rw [hIdef]; exact H.isFun_mkFun)
  have lvA : ∀ a, A₁ a → T.flat.Lv a := fun a ha =>
    ⟨H.mem_suc.mpr (Or.inl (P.sub a ha).1), (P.sub a ha).2⟩
  have onA : ∀ a, A₁ a → H.On a := fun a ha => H.on_mem T.hd (P.sub a ha).1
  -- the sequence and two levels above it
  obtain ⟨ep, hep, hepA⟩ := P.high (num (R + R + 5 + R + 1 + 2)) (ar.num_om _)
  obtain ⟨e, he, hes, hsege⟩ := H.exists_seg ar hep 0 (R + R + 5 + R + 1)
    ((ar.nf.le_iff _ _).mpr ⟨2, by ring⟩)
  obtain ⟨zz, hzz, hzs, hsegz⟩ := H.exists_seg ar hep (R + R + 5 + R + 1) 2 (le_refl _)
  have heA : ∀ i a, H.App e i a → A₂ a := fun i a h => by
    obtain ⟨j, hj⟩ := hes i a h
    exact hepA j a hj
  have hzA : ∀ j y, H.App zz j y → A₂ y := fun i a h => by
    obtain ⟨j, hj⟩ := hzs i a h
    exact hepA j a hj
  have hez : ∀ i a, H.App e i a → ∀ j y, H.App zz j y → a ∈ y := by
    intro i a hi j y hj
    obtain ⟨i', hi', rfl⟩ := ar.mem_num.mp (he.dom hi)
    obtain ⟨j', hj', rfl⟩ := ar.mem_num.mp (hzz.dom hj)
    refine hep.2.2.2 _ _ _ _ ((hsege i' hi' a).mpr hi) ((hsegz j' hj' y).mpr hj)
      (ar.num_mem.mpr ?_)
    rw [zero_add]
    exact le_trans hi' (ar.nf.le_add _ j')
  have hGe : H.GoodP num A₁ zz e (R + R + 5 + R + 1) :=
    ⟨he, fun i a h => ⟨(P.up a (heA i a h)).1, hez i a h⟩⟩
  have plc : ∀ w L, H.GoodP num A₁ zz w L → T.flat.Plc w := fun w L hw =>
    ⟨⟨_, hw.1⟩, fun k a h => lvA a (hw.2 k a h).1⟩
  -- a window of a placement, with two levels added above it if there is no room
  have win : ∀ (w : H.W) (L m₀ : N), H.GoodP num A₁ zz w L → m₀ + (R + R + 1) ≤ L →
      ∃ sg, H.IncSeq sg (num (R + R + 3)) ∧ (∀ k a, H.App sg k a → A₁ a) ∧
        ∀ j : N, j + 1 ≤ R + R + 3 → m₀ + j + 1 ≤ L →
          ∀ b, H.App w (num (m₀ + j)) b ↔ H.App sg (num j) b := by
    intro w L m₀ hw hm
    obtain ⟨wz, hwz, hwz1, -, hwz3⟩ := H.exists_concat ar hw.1 hzz
      (fun i j a y ha hy => (hw.2 i a ha).2 j y hy)
    obtain ⟨sg, hsg, hsw, hseg⟩ := H.exists_seg ar hwz m₀ (R + R + 3)
      (le_trans (le_of_eq (by ring)) (ar.nf.add_le_add_r hm 2))
    refine ⟨sg, hsg, fun k a hka => ?_, fun j hj hjL b => ?_⟩
    · obtain ⟨k', hk'⟩ := hsw k a hka
      rcases hwz3 k' a hk' with ⟨i', h⟩ | ⟨j', h⟩
      · exact (hw.2 i' a h).1
      · exact (P.up a (hzA j' a h)).1
    · rw [← hseg j hj b]
      exact (hwz1 (m₀ + j) hjL b).symm
  have colOf : ∀ sg, H.IncSeq sg (num (R + R + 3)) → (∀ k a, H.App sg k a → A₁ a) →
      ∃ c, c ∈ C ∧ H.App col (H.ran sg) c := by
    intro sg hsg hsA
    obtain ⟨c, hcC, hc⟩ := T.colQ_ex ar q R hC (H.ran sg)
    exact ⟨c, hcC, (happ _ _).mpr ⟨hA _ ⟨sg, hsg, fun z => H.mem_ran⟩ (fun z hz => by
      obtain ⟨k, hk⟩ := H.mem_ran.mp hz
      exact (P.sub z (hsA k z hk)).1), hc⟩⟩
  -- the common colour
  obtain ⟨sg1, hsg1, hsg1A, -⟩ := win e _ 0 hGe ((ar.nf.le_iff _ _).mpr ⟨R + 5, by ring⟩)
  obtain ⟨c0, hc0C, hc0⟩ := colOf sg1 hsg1 hsg1A
  obtain ⟨-, a0, bu0, bl0, rfl, -, -, -⟩ := (happ _ _).mp hc0
  have wcol : ∀ sg, H.IncSeq sg (num (R + R + 3)) → (∀ k a, H.App sg k a → A₁ a) →
      (∀ i : N, i + 1 ≤ q → (num i ∈ a0 ↔ T.flat.Tr ar (num i) (num R) sg)) ∧
      (∀ x : N, x + 1 ≤ q → (num x ∈ bu0 ↔ T.MarkV ar sg x R 0)) ∧
      (∀ x : N, x + 1 ≤ q → (num x ∈ bl0 ↔ T.MarkV ar sg x (R2 + 1) 0)) := by
    intro sg hsg hsA
    obtain ⟨c, hcC, hc⟩ := colOf sg hsg hsA
    have e0 := P.hom _ _ _ _ ⟨sg, hsg, fun z => H.mem_ran⟩ ⟨sg1, hsg1, fun z => H.mem_ran⟩
      (fun b hb => by
        obtain ⟨k, hk⟩ := H.mem_ran.mp hb
        exact hsA k b hk)
      (fun b hb => by
        obtain ⟨k, hk⟩ := H.mem_ran.mp hb
        exact hsg1A k b hk) hc hc0 hcC hc0C
    rw [e0] at hc
    exact T.colQ_spec ar hR hsg (fun k a h => lvA a (hsA k a h)) ((happ _ _).mp hc).2
  -- the truth of an atom at a position of a placement
  have key : ∀ i : N, i + 1 ≤ q → ∀ (w : H.W) (L pos : N), H.GoodP num A₁ zz w L → R ≤ pos →
      pos + R + 1 ≤ L → (T.flat.Tr ar (num i) (num pos) w ↔ num i ∈ a0) := by
    intro i hi w L pos hw h1 h2
    obtain ⟨m, rfl⟩ := (ar.nf.le_iff _ _).mp h1
    obtain ⟨sg, hsg, hsA, hseg⟩ := win w L m hw (by
      rw [show m + (R + R + 1) = R + m + R + 1 by ring]
      exact h2)
    rw [(wcol sg hsg hsA).1 i hi, show R + m = m + R by ring]
    exact FlatM.tr_loc ar (W := R + R + 1) (fun j hj b =>
      hseg j (le_trans hj ((ar.nf.le_iff _ _).mpr ⟨2, by ring⟩))
        (le_trans (show m + j + 1 ≤ m + (R + R + 1) by
            rw [add_assoc]; exact ar.nf.add_le_add_l hj m)
          (le_trans (le_of_eq (by ring)) h2)) b) i
      ⟨R, hrad i hi, ar.nf.add_le_add_r (ar.nf.add_le_add_l (hrad i hi) R) 1, rfl, rfl⟩
  have sube : ∀ (w : H.W) (L : N), H.IncSeq w (num L) → H.SubSeq w e → H.GoodP num A₁ zz w L :=
    fun w L hw hwe => ⟨hw, fun i a h => by
      obtain ⟨j, hj⟩ := hwe i a h
      exact hGe.2 j a hj⟩
  have hdec : ∀ i : N, i + 1 ≤ q →
      T.flat.AllT ar e (num i) (num R) ∨ T.flat.AllF ar e (num i) (num R) := by
    intro i hi
    by_cases h : num i ∈ a0
    · exact Or.inl ((FlatM.allT_iff ar).mpr fun w L p hw hwe h1 h2 =>
        (key i hi w L p (sube w L hw hwe) h1 h2).mpr h)
    · exact Or.inr ((FlatM.allF_iff ar).mpr fun w L p hw hwe h1 h2 htr =>
        h ((key i hi w L p (sube w L hw hwe) h1 h2).mp htr))
  have bRl : R + R + 1 ≤ R + R + 5 + R + 1 := (ar.nf.le_iff _ _).mpr ⟨R + 5, by ring⟩
  have allT_a0 : ∀ i : N, i + 1 ≤ q → T.flat.AllT ar e (num i) (num R) → num i ∈ a0 :=
    fun i hi h => (key i hi e _ R hGe (le_refl R) bRl).mp
      ((FlatM.allT_iff ar).mp h e _ R he (fun j a hj => ⟨j, hj⟩) (le_refl R) bRl)
  have htin : ∀ t t' : N, aIn t t' + 1 ≤ q → T.flat.AllT ar e (num (aIn t t')) (num R) →
      ∀ w L pos, H.GoodP num A₁ zz w L → R ≤ pos → pos + R + 1 ≤ L →
        T.flat.Tin ar t t' (num pos) w := by
    intro t t' hi hT w L pos hw h1 h2
    have htr := (key _ hi w L pos hw h1 h2).mpr (allT_a0 _ hi hT)
    have hp1 : ∃ b, H.App w (H.suc (num pos)) b := by
      rw [← ar.iso.succ]
      exact hw.1.tot (ar.num_mem.mpr (le_trans
        ((ar.nf.le_iff _ _).mpr ⟨R2 + 1, by rw [hR]; ring⟩) h2))
    exact (FlatM.tinR_iff ar ax (plc w L hw) hp1 t t').mp ((FlatM.tr_in ar).mp htr)
  -- the marker bits are false
  have rad : ∀ x : N, x + 1 ≤ q → 5 * x + 5 ≤ R := fun x hx =>
    le_trans ((ar.nf.le_iff _ _).mpr ⟨1, by ring⟩) (hrad x hx)
  obtain ⟨tw, htw, htws, hsegt⟩ := H.exists_seg ar he 0 (R + R + 2)
    ((ar.nf.le_iff _ _).mpr ⟨R + 4, by ring⟩)
  have htwA : ∀ k a, H.App tw k a → A₂ a := fun k a h => by
    obtain ⟨j, hj⟩ := htws k a h
    exact heA j a hj
  have lowA : ∀ k : N, ∃ s, H.IncSeq s (num k) ∧ ∀ i a, H.App s i a → A₁ a ∧ a ∈ u₀ :=
    fun k => P.low (num k) (ar.num_om k)
  have bit : ∀ (κ x : N), x + 1 ≤ q → κ + 4 + 1 ≤ R + R + 2 → 5 * x + 5 ≤ κ + 2 →
      κ + 2 + (5 * x + 5) + 1 ≤ R + R + 2 →
      (∀ sm, H.IncSeq sm (num (R + R + 3)) → (∀ k a, H.App sm k a → A₁ a) →
        T.MarkV ar sm x (1 + κ) 0) → False := by
    intro κ x hx hκ h1 h2 hall
    refine T.mark_free ar htw (fun k a h => lvA a (P.up a (htwA k a h)).1) κ x hκ h1 h2
      (A := fun m => A₁ m ∧ m ∈ u₀) (fun m hm => onA m hm.1) (fun m hm => lvA m hm.1)
      (fun m hm j y hy => H.on_mem_trans (onA y (P.up y (htwA j y hy)).1)
        (P.up y (htwA j y hy)).2 hm.2)
      lowA (fun m hm sm hsm h0 hsmt => hall sm (by
        rw [show R + R + 3 = 1 + (R + R + 2) by ring]
        exact hsm) ?_)
    intro k a hka
    obtain ⟨k', hk', rfl⟩ := ar.mem_num.mp (hsm.dom hka)
    rcases ar.nf.zero_or_succ k' with rfl | ⟨k'', rfl⟩
    · rw [(h0 a).mp hka]
      exact hm.1
    · have h' : k'' + 1 ≤ R + R + 2 :=
        ar.nf.le_of_add_le_add_r (c := 1) (le_trans hk' (le_of_eq (by ring)))
      rw [show k'' + 1 = 1 + k'' by ring] at hka
      exact (P.up a (htwA _ a ((hsmt k'' h' a).mp hka))).1
  have hbu0 : ∀ x : N, x + 1 ≤ q → ¬ num x ∈ bu0 := fun x hx hmem =>
    bit (R2 + 1) x hx ((ar.nf.le_iff _ _).mpr ⟨R2, by rw [hR]; ring⟩)
      (le_trans (rad x hx) ((ar.nf.le_iff _ _).mpr ⟨1, by rw [hR]; ring⟩))
      (le_trans (le_of_eq (by rw [hR]; ring))
        (le_trans (ar.nf.add_le_add_r (ar.nf.add_le_add_l (rad x hx) (R + 1)) 1)
          (le_of_eq (by ring))))
      fun sm hsm hsA => by
        have h := ((wcol sm hsm hsA).2.1 x hx).mp hmem
        rw [show 1 + (R2 + 1) = R by rw [hR]; ring]
        exact h
  have hbl0 : ∀ x : N, x + 1 ≤ q → ¬ num x ∈ bl0 := fun x hx hmem =>
    bit R2 x hx ((ar.nf.le_iff _ _).mpr ⟨R2 + 1, by rw [hR]; ring⟩)
      (le_trans (rad x hx) (le_of_eq (by rw [hR]; ring)))
      (le_trans (le_of_eq (by rw [hR]; ring))
        (le_trans (ar.nf.add_le_add_r (ar.nf.add_le_add_l (rad x hx) R) 1)
          ((ar.nf.le_iff _ _).mpr ⟨1, by ring⟩)))
      fun sm hsm hsA => by
        have h := ((wcol sm hsm hsA).2.2 x hx).mp hmem
        rw [show 1 + R2 = R2 + 1 by ring]
        exact h
  have hfree : ∀ x : N, x + 1 ≤ q → ∀ w L m₀, H.GoodP num A₁ zz w L → m₀ + (R + R + 3) ≤ L →
      ¬ T.MarkV ar w x (m₀ + R) m₀ ∧ ¬ T.MarkV ar w x (m₀ + (R2 + 1)) m₀ := by
    intro x hx w L m₀ hw hm
    obtain ⟨sg, hsg, hsA, hseg⟩ := win w L m₀ hw
      (le_trans ((ar.nf.le_iff _ _).mpr ⟨2, by ring⟩) hm)
    have hseg' : ∀ j : N, j + 1 ≤ R + R + 3 →
        ∀ b, H.App w (num (m₀ + j)) b ↔ H.App sg (num j) b := fun j hj b =>
      hseg j hj (le_trans (show m₀ + j + 1 ≤ m₀ + (R + R + 3) by
        rw [add_assoc]; exact ar.nf.add_le_add_l hj m₀) hm) b
    have hlvs : ∀ k a, H.App sg k a → T.flat.Lv a := fun k a h => lvA a (hsA k a h)
    have hw' := plc w L hw
    have b0 : (0 : N) + 1 ≤ R + R + 3 := (ar.nf.le_iff _ _).mpr ⟨R + R + 2, by ring⟩
    have e0 : H.lvl w (num m₀) = H.lvl sg (num 0) := by
      have h := lvl_loc ar hsg hseg' hw'.fn 0 b0
      rwa [add_zero] at h
    have locU := T.markF_loc ar hsg hseg' hw' hlvs x R (H.lvl sg (num 0))
      ((ar.nf.le_iff _ _).mpr ⟨R2, by rw [hR]; ring⟩)
      (le_trans (rad x hx) (ar.nf.le_add R 2))
      (le_trans (ar.nf.add_le_add_r (ar.nf.add_le_add_l (rad x hx) (R + 2)) 1)
        (le_of_eq (by ring)))
    have locL := T.markF_loc ar hsg hseg' hw' hlvs x (R2 + 1) (H.lvl sg (num 0))
      ((ar.nf.le_iff _ _).mpr ⟨R2 + 1, by rw [hR]; ring⟩)
      (le_trans (rad x hx) ((ar.nf.le_iff _ _).mpr ⟨1, by rw [hR]; ring⟩))
      (le_trans (le_of_eq (by rw [hR]; ring))
        (le_trans (ar.nf.add_le_add_r (ar.nf.add_le_add_l (rad x hx) (R + 1)) 1)
          ((ar.nf.le_iff _ _).mpr ⟨1, by ring⟩)))
    constructor
    · intro h
      rw [T.markV_eq, e0] at h
      exact hbu0 x hx (((wcol sg hsg hsA).2.1 x hx).mpr ((T.markV_eq ar sg x R 0).mpr (locU.mp h)))
    · intro h
      rw [T.markV_eq, e0] at h
      exact hbl0 x hx (((wcol sg hsg hsA).2.2 x hx).mpr
        ((T.markV_eq ar sg x (R2 + 1) 0).mpr (locL.mp h)))
  -- the admitted indices agree at the two positions
  have hidx : ∀ t x : N, t + 1 ≤ q → x + 1 ≤ q → ∀ j,
      T.IdxOf (H.lvl e (num (R + R + 2))) (H.lvl e (num (R + R + 1)))
        (T.flat.vl ar (num x) (num (R + R + 2)) e)
        (T.flat.vl ar (num t) (num (R + R + 1)) e) j →
      H.Cap (H.prod (num q) (num q)) u₀ (H.op (H.op (num t) (num x)) j) →
      T.IdxOf (H.lvl e (num (R + R + 1))) (H.lvl e (num (R + R)))
        (T.flat.vl ar (num x) (num (R + R + 1)) e) (T.flat.vl ar (num t) (num (R + R)) e) j := by
    intro t x ht hx j hj hcap
    have he' := plc e _ hGe
    obtain ⟨sgA, hsgA, hsAs, hsegA⟩ := H.exists_seg ar he (R + 1) (R + R + 3)
      ((ar.nf.le_iff _ _).mpr ⟨2, by ring⟩)
    obtain ⟨sgB, hsgB, hsBs, hsegB⟩ := H.exists_seg ar he R (R + R + 3)
      ((ar.nf.le_iff _ _).mpr ⟨3, by ring⟩)
    have hA2 : ∀ k a, H.App sgA k a → A₂ a := fun k a h => by
      obtain ⟨i, hi⟩ := hsAs k a h
      exact heA i a hi
    have hB2 : ∀ k a, H.App sgB k a → A₂ a := fun k a h => by
      obtain ⟨i, hi⟩ := hsBs k a h
      exact heA i a hi
    have lvsA : ∀ k a, H.App sgA k a → T.flat.Lv a := fun k a h => lvA a (P.up a (hA2 k a h)).1
    have lvsB : ∀ k a, H.App sgB k a → T.flat.Lv a := fun k a h => lvA a (P.up a (hB2 k a h)).1
    obtain ⟨cA, hcA⟩ := T.tabQ_ex ar q R (H.ran sgA)
    obtain ⟨cB, hcB⟩ := T.tabQ_ex ar q R (H.ran sgB)
    have cardA : H.Card (H.ran sgA) (num (R + R + 3)) := ⟨sgA, hsgA, fun z => H.mem_ran⟩
    have cardB : H.Card (H.ran sgB) (num (R + R + 3)) := ⟨sgB, hsgB, fun z => H.mem_ran⟩
    have ranA : ∀ b, b ∈ H.ran sgA → A₂ b := fun b hb => by
      obtain ⟨k, hk⟩ := H.mem_ran.mp hb
      exact hA2 k b hk
    have ranB : ∀ b, b ∈ H.ran sgB → A₂ b := fun b hb => by
      obtain ⟨k, hk⟩ := H.mem_ran.mp hb
      exact hB2 k b hk
    have hIA : H.App I (H.ran sgA) cA := (happI _ _).mpr
      ⟨hA _ cardA (fun z hz => (P.sub z (P.up z (ranA z hz)).1).1), hcA⟩
    have hIB : H.App I (H.ran sgB) cB := (happI _ _).mpr
      ⟨hA _ cardB (fun z hz => (P.sub z (P.up z (ranB z hz)).1).1), hcB⟩
    have bx1 : 5 * x + 5 ≤ R + 1 := le_trans (rad x hx) (ar.nf.le_add R 1)
    have bx2 : R + 1 + (5 * x + 5) + 1 ≤ R + R + 3 :=
      le_trans (ar.nf.add_le_add_r (ar.nf.add_le_add_l (rad x hx) (R + 1)) 1)
        ((ar.nf.le_iff _ _).mpr ⟨1, by ring⟩)
    have bt2 : R + (5 * t + 5) + 1 ≤ R + R + 3 :=
      le_trans (ar.nf.add_le_add_r (ar.nf.add_le_add_l (rad t ht) R) 1)
        ((ar.nf.le_iff _ _).mpr ⟨2, by ring⟩)
    have p1 : R + 1 + 1 ≤ R + R + 3 := (ar.nf.le_iff _ _).mpr ⟨R + 1, by ring⟩
    have p0 : R + 1 ≤ R + R + 3 := (ar.nf.le_iff _ _).mpr ⟨R + 2, by ring⟩
    -- the window at the upper position
    have hjA : T.IdxOf (H.lvl sgA (num (R + 1))) (H.lvl sgA (num R))
        (T.flat.vl ar (num x) (num (R + 1)) sgA) (T.flat.vl ar (num t) (num R) sgA) j := by
      have h := hj
      rw [show R + R + 2 = R + 1 + (R + 1) by ring, show R + R + 1 = R + 1 + R by ring,
        lvl_loc ar hsgA hsegA he'.fn (R + 1) p1, lvl_loc ar hsgA hsegA he'.fn R p0,
        T.vl_loc ar hsgA hsegA he' lvsA x (R + 1) bx1 bx2,
        T.vl_loc ar hsgA hsegA he' lvsA t R (rad t ht) bt2] at h
      exact h
    have hyA : H.op (H.op (num t) (num x)) j ∈ cA :=
      H.app_iff.mp ((T.tabQ_spec ar hsgA lvsA hcA t x ht hx j).mpr hjA)
    have hyB := P.idx _ _ _ _ _ cardA cardB ranA ranB hIA hIB hyA hcap
    have hjB := (T.tabQ_spec ar hsgB lvsB hcB t x ht hx j).mp (H.app_iff.mpr hyB)
    rw [show R + R + 1 = R + (R + 1) by ring, lvl_loc ar hsgB hsegB he'.fn (R + 1) p1,
      lvl_loc ar hsgB hsegB he'.fn R p0, T.vl_loc ar hsgB hsegB he' lvsB x (R + 1) bx1 bx2,
      T.vl_loc ar hsgB hsegB he' lvsB t R (rad t ht) bt2]
    exact hjB
  exact ⟨A₁, A₂, u₀, e, zz, ⟨P.sub, P.base, lowA, P.up, he, heA, hzA, hez, hdec, htin, hfree,
    hidx⟩⟩

/-! ### The index of a member is the same at the two positions -/

set_option maxHeartbeats 6400000 in
/-- **The indices agree.** For terms `f`, `x` whose first and third conditions hold as atoms, and a term
`t` below `q`: the index of the value of `t` among the members of the value of `x` is admitted
by `u₀`, so it is the same at the positions `2R + 1` and `2R`. -/
theorem homog_idx (ar : H.Arith E num) (hΛ : H.CanLad T.Λ (H.suc T.d))
    (hini : ∀ w : H.W, ∃ Z, IsBd w Z) {q R R2 : N} (hR : R = R2 + 1 + 1)
    (hrad : ∀ i : N, i + 1 ≤ q → 5 * i + 6 ≤ R) {A₁ A₂ : H.W → Prop} {u₀ e zz : H.W}
    (hH : T.Homog ar q R R2 A₁ A₂ u₀ e zz) (f x t : N)
    (b1 : aIn f (k1T f (kwT x)) + 1 ≤ q) (b2 : aIn f (k2T f (kwT x)) + 1 ≤ q)
    (b3 : aIn f (k3T f (kwT x)) + 1 ≤ q) (bt : aIn t x + 1 ≤ q)
    (t1 : T.flat.AllT ar e (num (aIn f (k1T f (kwT x)))) (num R))
    (t3 : T.flat.AllT ar e (num (aIn f (k3T f (kwT x)))) (num R)) {j : H.W}
    (hj : T.IdxOf (H.lvl e (num (R + R + 2))) (H.lvl e (num (R + R + 1)))
      (T.flat.vl ar (num x) (num (R + R + 2)) e) (T.flat.vl ar (num t) (num (R + R + 1)) e) j) :
    T.IdxOf (H.lvl e (num (R + R + 1))) (H.lvl e (num (R + R)))
      (T.flat.vl ar (num x) (num (R + R + 1)) e) (T.flat.vl ar (num t) (num (R + R)) e) j := by
  have ax := T.flat_ax
  have nf := ar.nf
  have tq : t + 1 ≤ q := le_trans (nf.add_le_add_r (nf.le_aIn_left t x) 1) bt
  have xq : x + 1 ≤ q := le_trans (nf.add_le_add_r (nf.le_aIn_right t x) 1) bt
  have radx : 5 * x + 5 ≤ R := le_trans ((nf.le_iff _ _).mpr ⟨1, by ring⟩) (hrad x xq)
  have lvA : ∀ a, A₁ a → T.flat.Lv a := fun a ha =>
    ⟨H.mem_suc.mpr (Or.inl (hH.sub a ha).1), (hH.sub a ha).2⟩
  have onA : ∀ a, A₁ a → H.On a := fun a ha => H.on_mem T.hd (hH.sub a ha).1
  refine hH.idx t x tq xq j hj ⟨H.op (num t) (num x), j, rfl,
    H.op_mem_prod.mpr ⟨ar.num_mem.mpr tq, ar.num_mem.mpr xq⟩, ?_⟩
  -- the placement `p`: `2R + 4` levels below `u₀`, then `u₀`, then `e`
  obtain ⟨s₀, hs₀, hs₀A⟩ := hH.low (R + R + 4)
  obtain ⟨s1, hs1, hs1v⟩ := H.exists_seq1 ar (onA u₀ hH.base)
  obtain ⟨p1, hp1, hp1a, hp1b, hp1c⟩ := H.exists_concat ar hs₀ hs1 (fun i j a y ha hy => by
    rw [((hs1v j y).mp hy).2]
    exact (hs₀A i a ha).2)
  have p1A : ∀ k a, H.App p1 k a → A₁ a ∧ (a ∈ u₀ ∨ a = u₀) := fun k a h => by
    rcases hp1c k a h with ⟨i', h'⟩ | ⟨j', h'⟩
    · exact ⟨(hs₀A i' a h').1, Or.inl (hs₀A i' a h').2⟩
    · rw [((hs1v j' a).mp h').2]
      exact ⟨hH.base, Or.inr rfl⟩
  have below : ∀ a y, (a ∈ u₀ ∨ a = u₀) → A₂ y → a ∈ y := fun a y ha hy => by
    rcases ha with ha | ha
    · exact H.on_mem_trans (onA y (hH.up y hy).1) (hH.up y hy).2 ha
    · rw [ha]
      exact (hH.up y hy).2
  obtain ⟨p, hp, hpa, hpb, hpc⟩ := H.exists_concat ar hp1 hH.he (fun i j a y ha hy =>
    below a y (p1A i a ha).2 (hH.heA j y hy))
  have hGp : H.GoodP num A₁ zz p (R + R + 4 + 1 + (R + R + 5 + R + 1)) := ⟨hp, fun k a h => by
    rcases hpc k a h with ⟨i', h'⟩ | ⟨j', h'⟩
    · exact ⟨(p1A i' a h').1, fun jz y hy => below a y (p1A i' a h').2 (hH.hzA jz y hy)⟩
    · exact ⟨(hH.up a (hH.heA j' a h')).1, hH.hez j' a h'⟩⟩
  have hlvp : ∀ k a, H.App p k a → T.flat.Lv a := fun k a h => lvA a (hGp.2 k a h).1
  have hvp : T.flat.Plc p := ⟨⟨_, hp⟩, hlvp⟩
  have hlve : ∀ k a, H.App e k a → T.flat.Lv a := fun k a h => lvA a (hH.up a (hH.heA k a h)).1
  -- the level `u₀` is at the position `2R + 4`
  have hu₀p : H.lvl p (num (R + R + 4)) = u₀ := by
    have h1 : H.App p1 (num (R + R + 4)) u₀ := by
      have h := (hp1b 0 (le_of_eq (zero_add 1)) u₀).mpr ((hs1v _ _).mpr ⟨rfl, rfl⟩)
      rwa [add_zero] at h
    exact (H.lvl_eq hvp.fn ((hpa (R + R + 4) (le_refl _) u₀).mpr h1)).symm
  -- conditions 1 and 3 hold in the frames of `p`
  have flags : ∀ pos : N, R ≤ pos → pos + R + 1 ≤ R + R + 4 + 1 + (R + R + 5 + R + 1) →
      T.flat.Tin ar f (k1T f (kwT x)) (num pos) p ∧
        T.flat.Tin ar f (k3T f (kwT x)) (num pos) p := fun pos h1 h2 =>
    ⟨hH.tin _ _ b1 t1 p _ pos hGp h1 h2,
      hH.tin _ _ b3 t3 p _ pos hGp h1 h2⟩
  -- the index set at the position `2R + 1` of `p`
  have pos : ∀ a : N, a + 1 ≤ R + R + 4 + 1 + (R + R + 5 + R + 1) → ∃ b, H.App p (num a) b :=
    fun a ha => hp.tot (ar.num_mem.mpr ha)
  obtain ⟨Jp, hJp⟩ := T.idxSet_ex
    (hlvp _ _ (H.lvl_spec (pos (R + R + 1) ((nf.le_iff _ _).mpr ⟨R + R + R + 9, by ring⟩))))
    (H.lvl p (num (R + R + 1 + 1))) (T.flat.vl ar (num x) (num (R + R + 1 + 1)) p)
  -- the bound
  have eA : R2 + 1 + (R + 1) + 2 = R + R + 1 + 1 := by rw [hR]; ring
  have eB : R2 + 1 + (R + 1) + 1 = R + R + 1 := by rw [hR]; ring
  obtain ⟨L', hL', hbd⟩ := T.idx_bound' ar hp hlvp (f := f) (x := x) (b₀ := R2 + 1) (D := R + 1)
    (J := Jp) ((nf.le_iff _ _).mpr ⟨R + R + R + 5, by rw [hR]; ring⟩)
    (fun jj hjj => by
      obtain ⟨c, hc⟩ := (nf.le_iff _ _).mp hjj
      have g := flags (R2 + 1 + jj + 4) ((nf.le_iff _ _).mpr ⟨jj + 3, by rw [hR]; ring⟩)
        ((nf.le_iff _ _).mpr ⟨c + (R + R + 6), by
          rw [show R2 + 1 + jj + 4 + R + 1 + (c + (R + R + 6)) =
            R2 + (jj + c) + (R + R + R + 12) by ring, hc, hR]
          ring⟩)
      exact ⟨g.1, g.2⟩)
    (by
      rw [show R2 + 1 + (R + 1) = R + R by rw [hR]; ring, show R2 + 1 + 1 = R from hR.symm]
      exact (hH.free x xq p _ R hGp ((nf.le_iff _ _).mpr ⟨R + R + 8, by ring⟩)).1)
    (by
      rw [eA, eB]
      exact hJp)
  rw [show R2 + 1 + (R + 1) + 4 = R + R + 4 by rw [hR]; ring, hu₀p] at hL'
  -- the index set of `e` at the position `2R + 1` is that of `p` at the position `2R + 1`
  obtain ⟨J, hJs, hjJ⟩ := T.idxOf_set hj
  have hJs' : T.IdxSet (H.lvl p (num (R + R + 1 + (R + R + 4 + 1) + 1)))
      (H.lvl p (num (R + R + 1 + (R + R + 4 + 1))))
      (T.flat.vl ar (num x) (num (R + R + 1 + (R + R + 4 + 1) + 1)) p) J := by
    rw [show R + R + 1 + (R + R + 4 + 1) + 1 = R + R + 4 + 1 + (R + R + 2) by ring,
      show R + R + 1 + (R + R + 4 + 1) = R + R + 4 + 1 + (R + R + 1) by ring,
      lvl_loc ar hH.he hpb hvp.fn (R + R + 2) ((nf.le_iff _ _).mpr ⟨R + 3, by ring⟩),
      lvl_loc ar hH.he hpb hvp.fn (R + R + 1) ((nf.le_iff _ _).mpr ⟨R + 4, by ring⟩),
      T.vl_loc ar hH.he hpb hvp hlve x (R + R + 2) (le_trans radx ((nf.le_iff _ _).mpr ⟨R + 2, by ring⟩))
        (le_trans (nf.add_le_add_r (nf.add_le_add_l radx (R + R + 2)) 1)
          ((nf.le_iff _ _).mpr ⟨3, by ring⟩))]
    exact hJs
  have eJ : H.Embeds146 J Jp := T.idx_embed_chain ar hp hlvp (M := R + R + R + R + 11)
    ((nf.le_iff _ _).mpr ⟨R, by ring⟩) f x (R + R + 1)
    (fun k hk hkM => by
      obtain ⟨c, hc⟩ := (nf.le_iff _ _).mp hk
      obtain ⟨c', hc'⟩ := (nf.le_iff _ _).mp hkM
      exact flags (k + 4) ((nf.le_iff _ _).mpr ⟨R + 1 + c + 4, by rw [← hc]; ring⟩)
        ((nf.le_iff _ _).mpr ⟨c' + 1, by
          rw [show k + 4 + R + 1 + (c' + 1) = k + 5 + 1 + c' + R by ring, hc']
          ring⟩))
    hJp (R + R + 4 + 1) (le_of_eq (by ring)) J hJs'
  -- the level of the ladder after `u₀`, and its least bound
  obtain ⟨Z, hZ⟩ := H.exists_lBd hini L'
  have hu₀d : u₀ ∈ T.d := (hH.sub u₀ hH.base).1
  have hsuc : H.suc u₀ ∈ H.suc (H.suc T.d) := H.mem_suc.mpr (Or.inl
    ((H.on_suc_mem_or T.d T.hd u₀ hu₀d).elim (fun h => H.mem_suc.mpr (Or.inl h))
      (fun h => H.mem_suc.mpr (Or.inr h))))
  obtain ⟨Y, eY, _, hCY⟩ := hJs
  exact ⟨T.Λ, H.suc T.d, L', Z, H.suc_on T.hd, hsuc, hΛ, hL', hZ, bound_embeds hCY (eJ.trans hbd) hZ.1 j hjJ⟩

/-! ### The clauses -/

set_option maxHeartbeats 6400000 in
/-- **The clauses for NF and for the Axiom of Cantorian Sets, from the classes of `Host.Prep`.**
In a host in which the sets that precede the subsets of a set are members of one set, for a
tower with the canonical ladder: if every two functions of the host on the sets of `2R + 3`
levels have classes as in `Host.Prep`, then some sequence of levels gives a truth assignment
that satisfies the instances below `q` of N and of the clauses for the Axiom of Cantorian
Sets. -/
theorem cantor_sound_gen (ar : H.Arith E num) (hΛ : H.CanLad T.Λ (H.suc T.d))
    (hini : ∀ w : H.W, ∃ Z, IsBd w Z) {q R R2 : N} (hR : R = R2 + 1 + 1)
    (hrad : ∀ i : N, i + 1 ≤ q → 5 * i + 6 ≤ R) {C : H.W} (hC : H.Closed C)
    (hprep : ∀ col I, H.IsFun col → H.IsFun I → ∃ (A₁ A₂ : H.W → Prop) (u₀ : H.W),
      H.Prep T.d (num (R + R + 3)) C col I (H.Cap (H.prod (num q) (num q))) A₁ A₂ u₀) :
    ∃ e, NSat (fun i => T.flat.AllT ar e (num i) (num R)) q ∧
      KSat (fun i => T.flat.AllT ar e (num i) (num R)) q := by
  obtain ⟨A₁, A₂, u₀, e, zz, hH⟩ := T.sound_hom ar hR hrad hC hprep
  have ax := T.flat_ax
  have cax := T.flat_cax
  have nf := ar.nf
  have lvA : ∀ a, A₁ a → T.flat.Lv a := fun a ha =>
    ⟨H.mem_suc.mpr (Or.inl (hH.sub a ha).1), (hH.sub a ha).2⟩
  have hlv : ∀ k a, H.App e k a → T.flat.Lv a := fun k a h => lvA a (hH.up a (hH.heA k a h)).1
  have hv : T.flat.Plc e := ⟨⟨_, hH.he⟩, hlv⟩
  have hGe : H.GoodP num A₁ zz e (R + R + 5 + R + 1) :=
    ⟨hH.he, fun i a h => ⟨(hH.up a (hH.heA i a h)).1, hH.hez i a h⟩⟩
  refine ⟨e, FlatM.nsat_of_dec ar ax hH.he hlv ((nf.le_iff _ _).mpr ⟨R, by ring⟩) hH.dec,
    FlatM.ksat_of_dec ar ax cax (B := R) hH.he hlv (le_refl _) hH.dec ?_ ?_⟩
  · -- the graph of the singleton map
    intro f x b1 b2 b3 t1 t3
    have xq : x + 1 ≤ q := le_trans (nf.add_le_add_r (le_trans (nf.le_kwT x)
      (le_trans (nf.le_tm_right 23 f (kwT x)) (nf.le_aIn_right f (k1T f (kwT x))))) 1) b1
    have fr := hH.free x xq e _ R hGe ((nf.le_iff _ _).mpr ⟨3, by ring⟩)
    have h := T.sg_at' ar hH.he hlv (f := f) (x := x) (b₀ := R2 + 1) (D := R)
      ((nf.le_iff _ _).mpr ⟨R, by rw [hR]; ring⟩)
      (fun jj hjj => by
        obtain ⟨c, hc⟩ := (nf.le_iff _ _).mp hjj
        have h1 : R ≤ R2 + 1 + jj + 4 := (nf.le_iff _ _).mpr ⟨jj + 3, by rw [hR]; ring⟩
        have h2 : R2 + 1 + jj + 4 + R + 1 ≤ R + R + 5 + R + 1 := (nf.le_iff _ _).mpr ⟨c + 1, by
          rw [show R2 + 1 + jj + 4 + R + 1 + (c + 1) = R2 + (jj + c) + (R + 7) by ring, hc, hR]
          ring⟩
        exact ⟨hH.tin _ _ b1 t1 e _ _ hGe h1 h2, hH.tin _ _ b3 t3 e _ _ hGe h1 h2⟩)
      (by
        rw [show R2 + 1 + (R + 1) = R + R by rw [hR]; ring, show R2 + 1 + 1 = R from hR.symm]
        exact fr.1)
      (by
        rw [show R2 + 1 + R = R + (R2 + 1) by ring, show R2 + 1 + 1 = R from hR.symm]
        exact fr.2)
    rw [show R2 + 1 + (R + 1) = R + R by rw [hR]; ring] at h
    exact h
  · -- the indices
    intro f x t b1 b2 b3 bt t1 t3 _ Y Y' J J' ec ec' j hY hY' hC hC' hj
    have e1 : H.suc (num (R + R)) = num (R + R + 1) := (ar.iso.succ _).symm
    have e2 : H.suc (H.suc (num (R + R))) = num (R + R + 2) := (num_add2 ar _).symm
    have hp2 : ∃ b, H.App e (H.suc (H.suc (num (R + R)))) b := by
      rw [e2]
      exact hH.he.tot (ar.num_mem.mpr ((nf.le_iff _ _).mpr ⟨R + 3, by ring⟩))
    have hYn := hY
    have hjn := hj
    rw [e2, e1] at hYn
    rw [e1] at hjn
    obtain ⟨Y0, J0, e0, hY0, hC0, hj0⟩ := T.homog_idx ar hΛ hini hR hrad hH f x t b1 b2 b3 bt
      t1 t3 ⟨Y, J, ec, hYn, hC, hjn⟩
    rw [← e1] at hY0
    have eY : Y0 = Y' := H.ext' fun b => (hY0 b).trans
      ((and_congr_right fun hb => (T.ext_us ar hv x (kb := num (R + R)) hp2 hb).symm).trans
        (hY' b).symm)
    rw [eY] at hC0
    obtain ⟨-, e3⟩ := canEn_unique hC0 hC'
    rw [← e3]
    exact hj0

end Tower

end Host
