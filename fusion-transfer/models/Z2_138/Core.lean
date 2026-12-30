import World
/- The algebra left by the seven rows after the maximal quotient.
   There is no projection at the start. -/
namespace Seven
class Core (P : Type) where
  p : P
  q : P
  sep : p ≠ q
  cell : P → P → P
  rd : P → P → P
  diag : ∀ x t, rd (cell x t) x = t
  Map : (P → P) → Prop
  off0 : ∀ x y, x ≠ y → ∀ f, Map f → rd (cell x (f p)) y = rd (cell x (f q)) y
  input : Map (fun x => x)
  const : ∀ a, Map (fun _ => a)
  comp : ∀ {f g}, Map f → Map g → Map (fun x => f (g x))
  code : ∀ {f g}, Map f → Map g → Map (fun x => cell (f x) (g x))
  read : ∀ {f g}, Map f → Map g → Map (fun x => rd (f x) (g x))
  inverse : ∀ {f}, Map f → ∃ g, Map g ∧ ∀ t, f (g (f t)) = f t
open Core
noncomputable section
open Classical
variable {P : Type} [Core P]
def D (x y t : P) := rd (cell x t) y
theorem Ddiag (x t : P) : D x x t = t := diag x t
theorem mapD {f g j : P → P} (a : Map f) (b : Map g) (c : Map j) :
   Map (fun x => D (f x) (g x) (j x)) := read (code a c) b
def k : P := D p q p
theorem diff (x y : P) (n : x ≠ y) : D x y p = D x y q := off0 x y n _ input
theorem idem : D p q (k : P) = k := by
  have m : Map (fun z : P => D z q p) := mapD input (const q) (const p)
  have h := off0 p q sep _ m
  rw [Ddiag] at h
  exact h
def yes : P := if (p : P)=k then q else p
theorem distinct : (yes : P) ≠ k := by
  unfold yes
  split
  next e => exact fun g => sep (P:=P) (e.trans g.symm)
  next e => exact e
def N (x y t : P) := D (D x y p) (D x y q) t
theorem neg_gate (x y t : P) : N x y t = if x=y then D p q t else t := by
  unfold N
  split
  next e => subst y;rw [Ddiag,Ddiag]
  next e => rw [diff _ _ e,Ddiag]
theorem collapse_yes : D p q (yes : P) = k := by
  unfold yes
  split
  · exact (diff _ _ (sep (P:=P))).symm
  · rfl
theorem mapN {f g j : P → P} (a : Map f) (b : Map g) (c : Map j) :
   Map (fun x => N (f x) (g x) (j x)) :=
  mapD (mapD a b (const _)) (mapD a b (const _)) c
def bit (b : Prop) : P := if b then yes else k
def Test (A : P → Prop) := Map (fun x => bit (P:=P) (A x))
theorem msame {f g : P → P} (a : Map f) (e : ∀ x, f x = g x) : Map g := (funext e) ▸ a
theorem tsame {A B : P → Prop} (a : Test A) (e : ∀ x, A x ↔ B x) : Test B :=
  (funext fun x => propext (e x)) ▸ a
theorem via {A : P → Prop} {f : P → P} (a : Test A) (b : Map f) : Test (fun x => A (f x)) := comp a b
theorem tne {f g : P → P} (a : Map f) (b : Map g) : Test (fun x => f x ≠ g x) := by
  apply msame (mapN a b (const yes))
  intro x
  rw [neg_gate,collapse_yes]
  by_cases e : f x=g x <;> simp [bit,e]
theorem tnot {A : P → Prop} (a : Test A) : Test (fun x => ¬ A x) := by
  apply tsame (tne (show Map (fun x => bit (P:=P) (A x)) from a) (const yes))
  intro x
  by_cases e : A x <;> simp [bit,e,Ne.symm (distinct (P:=P))]
theorem teq {f g : P → P} (a : Map f) (b : Map g) : Test (fun x => f x = g x) :=
  tsame (tnot (tne a b)) (fun _ => Classical.not_not)
theorem tand {A B : P → Prop} (a : Test A) (b : Test B) : Test (fun x => A x ∧ B x) := by
  apply msame (mapN (show Map (fun x => bit (P:=P) (A x)) from a) (const k)
    (show Map (fun x => bit (P:=P) (B x)) from b))
  intro x
  rw [neg_gate]
  by_cases e : A x <;> by_cases h : B x <;> simp [bit,e,h,distinct,collapse_yes,idem]
theorem tor {A B : P → Prop} (a : Test A) (b : Test B) : Test (fun x => A x ∨ B x) :=
  tsame (tnot (tand (tnot a) (tnot b))) (fun x => by by_cases e : A x <;> simp [e])
theorem tprop (A : Prop) : Test (fun _ : P => A) := const _

theorem back {f : P → P} (m : Map f) : ∃ h, Map h ∧ ∀ y, (∃ x, f x = y) → f (h y) = y := by
  obtain ⟨h,mh,e⟩ := inverse m
  exact ⟨h,mh,by rintro _ ⟨x,rfl⟩; exact e x⟩
theorem leftInv {f : P → P} (m : Map f) (inj : ∀ x y, f x = f y → x = y) :
    ∃ h, Map h ∧ ∀ x, h (f x) = x := by
  obtain ⟨h,mh,e⟩ := inverse m
  exact ⟨h,mh,fun x => inj _ _ (e x)⟩

/-- Two bits give three separated codes. -/
theorem three : ∃ a b c : P, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ A B : P → Prop, Test A → Test B →
    Map (fun x => if A x then a else if B x then b else c) := by
  have two : D k yes (yes : P) = D k yes k := by
    have m : Map (fun z : P => bit (P:=P) (z = p)) := teq input (const p)
    have h := off0 (k:P) yes (Ne.symm distinct) _ m
    simpa [bit,Ne.symm (sep (P:=P)),D] using h
  have ab : cell yes (yes : P) ≠ cell yes k := fun e =>
    distinct (P:=P) (by have := congrArg (fun z => rd z yes) e; simpa only [diag] using this)
  have ex : ∃ C : Prop, cell yes (yes:P) ≠ cell k (bit C) ∧ cell yes (k:P) ≠ cell k (bit C) := by
    apply Classical.byContradiction
    intro no
    have t (C : Prop) : cell yes (yes:P) = cell k (bit C) ∨ cell yes (k:P) = cell k (bit C) := by
      apply Classical.byContradiction
      intro h
      exact no ⟨C,fun e => h (.inl e),fun e => h (.inr e)⟩
    have r1 (u v : P) (e : cell yes u = cell k v) : u = D k yes v := by
      have := congrArg (fun z => rd z yes) e
      simpa only [diag,D] using this
    have r2 (u v w : P) (e : cell yes u = cell k v) (e' : cell yes u = cell k w) : v = w := by
      have := congrArg (fun z => rd z k) (e.symm.trans e')
      simpa only [diag] using this
    have bt : bit (P:=P) True = yes := by simp [bit]
    have bf : bit (P:=P) False = k := by simp [bit]
    rcases t True with h|h <;> rcases t False with g|g <;> rw [bt] at h <;> rw [bf] at g
    · exact distinct (r2 _ _ _ h g)
    · exact distinct ((r1 _ _ h).trans (two.trans (r1 _ _ g).symm))
    · exact distinct ((r1 _ _ g).trans (two.symm.trans (r1 _ _ h).symm))
    · exact distinct (r2 _ _ _ h g)
  obtain ⟨C,ac,bc⟩ := ex
  refine ⟨_,_,_,ab,ac,bc,?_⟩
  intro A B ta tb
  have m : Map (fun x => cell (bit (P:=P) (A x ∨ B x)) (bit (A x ∨ (¬ B x ∧ C)))) :=
    code (tor ta tb) (tor ta (tand (tnot tb) (tprop C)))
  apply msame m
  intro x
  by_cases h : A x <;> by_cases g : B x <;> simp [h,g,bit]

theorem interp {x y : P} (n : x ≠ y) (u v : P) : ∃ f, Map f ∧ f x = u ∧ f y = v := by
  by_cases e : cell x u = cell y v
  · refine ⟨fun z => rd (cell x u) z,read (const _) input,diag _ _,?_⟩
    show rd (cell x u) y = v
    rw [e,diag]
  obtain ⟨a,b,c,ab,ac,bc,m⟩ := three (P:=P)
  have mf := m _ _ (teq input (const (cell x u))) (teq input (const (cell y v)))
  have mg := m _ _ (teq input (const x)) (teq input (const y))
  obtain ⟨h,mh,hh⟩ := back mf
  refine ⟨_,read (comp mh mg) input,?_,?_⟩
  · have := hh a ⟨cell x u,by simp⟩
    have g : h a = cell x u := by
      apply Classical.byContradiction
      intro bad
      simp only [bad,ite_false] at this
      split at this
      · exact ab this.symm
      · exact ac this.symm
    simp [g,diag]
  · have := hh b ⟨cell y v,by simp [Ne.symm e]⟩
    have g : h b = cell y v := by
      apply Classical.byContradiction
      intro bad
      simp only [bad,ite_false] at this
      split at this
      · exact ab this
      · exact bc this.symm
    simp [g,diag,Ne.symm n]

theorem off {x y : P} (n : x ≠ y) (u v : P) : D x y u = D x y v := by
  obtain ⟨f,m,a,b⟩ := interp (sep (P:=P)) u v
  have := off0 x y n f m
  rwa [a,b] at this
theorem other (x : P) : ∃ y, y ≠ x := by
  by_cases h : p = x
  · exact ⟨q,fun e => sep (P:=P) (h.trans e.symm)⟩
  · exact ⟨p,h⟩

theorem condOff {A : P → Prop} (a : Test A) {f : P → P} (m : Map f) {x y : P} (n : x ≠ y) :
    Map (fun z => if A z then f z else D x y p) := by
  obtain ⟨g,mg,g1,g2⟩ := interp (distinct (P:=P)) x y
  apply msame (read (code (const x) m) (comp mg a))
  intro z
  by_cases h : A z
  · simp [h,bit,g1,diag]
  · simp only [h,bit,ite_false,g2]
    exact off n _ _

/-- An injective represented map which misses a value of a closed gate. -/
theorem inject : ∃ (i : P → P) (x y : P), x ≠ y ∧ Map i ∧ (∀ u v, i u = i v → u = v) ∧
    ∀ u, i u ≠ D x y p := by
  by_cases h : ∃ x y s : P, x ≠ y ∧ D x y p ≠ cell s (rd (D x y p) s)
  · obtain ⟨x,y,s,n,ne⟩ := h
    refine ⟨fun u => cell s u,x,y,n,code (const s) input,?_,?_⟩
    · intro u v e
      have := congrArg (fun z => rd z s) e
      simpa only [diag] using this
    · intro u e
      apply ne
      rw [← e,diag]
  have all (x y s : P) (n : x ≠ y) : D x y p = cell s (rd (D x y p) s) :=
    Classical.byContradiction fun b => h ⟨x,y,s,n,b⟩
  have ev (x y s t : P) (n : x ≠ y) (m : s ≠ t) : rd (D x y p) t = D s t p := by
    have e := congrArg (fun z => rd z t) (all x y s n)
    exact e.trans (off m _ _)
  let e : P := D p q p
  have one (x y : P) (n : x ≠ y) : D x y p = e := by
    obtain ⟨s,hs⟩ := other (p : P)
    rw [all x y p n,ev x y s p n hs,← ev p q s p sep hs]
    exact (all p q p sep).symm
  have ree (t : P) : rd e t = e := by
    obtain ⟨s,hs⟩ := other t
    exact (ev p q s t sep hs).trans (one s t hs)
  obtain ⟨n,hn⟩ := other e
  refine ⟨fun u => cell u n,p,q,sep,code input (const n),?_,?_⟩
  · intro u v eq
    apply Classical.byContradiction
    intro ne
    have := congrArg (fun z => rd z u) eq
    dsimp only at this
    rw [diag] at this
    exact hn (this.trans ((off (Ne.symm ne) n p).trans (one v u (Ne.symm ne))))
  · intro u eq
    have := congrArg (fun z => rd z u) eq
    dsimp only at this
    rw [diag] at this
    exact hn (this.trans (ree u))

theorem edit {A : P → Prop} (a : Test A) (w : P) {f : P → P} (m : Map f) :
    Map (fun z => if A z then w else f z) := by
  obtain ⟨i,x,y,n,mi,inj,miss⟩ := inject (P:=P)
  have mg := condOff (tnot (tor a (teq m (const w)))) (comp mi m) n
  have mF := condOff (tnot (teq input (const w))) mi n
  obtain ⟨h,mh,eh⟩ := leftInv mF (by
    intro u v e
    by_cases hu : u = w <;> by_cases hv : v = w <;> simp only [hu,hv,not_true,not_false_eq_true,ite_true,ite_false] at e
    · rw [hu,hv]
    · exact (miss _ e.symm).elim
    · exact (miss _ e).elim
    · exact inj _ _ e)
  apply msame (comp mh mg)
  intro z
  have hw := eh w
  simp only [not_true,ite_false] at hw
  by_cases e : A z
  · simp [e,hw]
  by_cases e' : f z = w
  · simp [e,e',hw]
  · have := eh (f z)
    simp only [e',not_false_eq_true,ite_true] at this
    simp [e,e',this]

theorem avoid1 (e : P) : ∃ i : P → P, Map i ∧ (∀ u v, i u = i v → u = v) ∧ ∀ u, i u ≠ e := by
  obtain ⟨i,x,y,n,mi,inj,miss⟩ := inject (P:=P)
  by_cases h : e = D x y p
  · exact ⟨i,mi,inj,fun u => h ▸ miss u⟩
  refine ⟨_,edit (teq mi (const e)) (D x y p) mi,?_,?_⟩
  · intro u v e1
    by_cases hu : i u = e <;> by_cases hv : i v = e <;> simp only [hu,hv,ite_true,ite_false] at e1
    · exact inj _ _ (hu.trans hv.symm)
    · exact (miss _ e1.symm).elim
    · exact (miss _ e1).elim
    · exact inj _ _ e1
  · intro u
    by_cases hu : i u = e <;> simp only [hu,ite_true,ite_false]
    · exact Ne.symm h
    · exact hu
theorem avoid2 (a b : P) : ∃ i : P → P, Map i ∧ (∀ u v, i u = i v → u = v) ∧ (∀ u, i u ≠ a) ∧ ∀ u, i u ≠ b := by
  obtain ⟨i,mi,ii,ia⟩ := avoid1 a
  by_cases h : ∃ z, i z = b
  · obtain ⟨z,rfl⟩ := h
    obtain ⟨j,mj,ij,jz⟩ := avoid1 z
    exact ⟨_,comp mi mj,fun u v e => ij _ _ (ii _ _ e),fun u => ia _,fun u e => jz u (ii _ _ e)⟩
  · exact ⟨i,mi,ii,ia,fun u e => h ⟨u,e⟩⟩

/-- Two represented injections with disjoint ranges, both missing `a` and `b`. -/
theorem split2 (a b : P) : ∃ i j : P → P, Map i ∧ Map j ∧ (∀ u v, i u = i v → u = v) ∧
    (∀ u v, j u = j v → u = v) ∧ (∀ u v, i u ≠ j v) ∧
    (∀ u, i u ≠ a ∧ i u ≠ b) ∧ (∀ u, j u ≠ a ∧ j u ≠ b) := by
  obtain ⟨e,x,y,n,me,inj,miss⟩ := inject (P:=P)
  obtain ⟨w,mw,iw,wa,wb⟩ := avoid2 a b
  have re {s u v : P} (h : cell s (e u) = cell s (e v)) : u = v := by
    have := congrArg (fun z => rd z s) h
    simp only [diag] at this
    exact inj _ _ this
  refine ⟨fun u => w (cell y (e u)),fun u => w (cell x (e u)),comp mw (code (const y) me),
    comp mw (code (const x) me),fun u v h => re (iw _ _ h),fun u v h => re (iw _ _ h),?_,
    fun u => ⟨wa _,wb _⟩,fun u => ⟨wa _,wb _⟩⟩
  intro u v h
  have h' := congrArg (fun z => rd z y) (iw _ _ h)
  simp only [diag] at h'
  exact miss u (h'.trans (off n _ _))

/-- Tables with prescribed values at two fixed keys give two maps jointly onto all pairs. -/
theorem projections_of {a b : P} (h : ∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b → x ≠ y →
    ∃ s, rd s a = x ∧ rd s b = y) :
    ∃ l r : P → P, Map l ∧ Map r ∧ ∀ x y, ∃ s, l s = x ∧ r s = y := by
  obtain ⟨i,j,mi,mj,ii,ij,ne,ia,ja⟩ := split2 a b
  obtain ⟨i',mi',ei⟩ := leftInv mi ii
  obtain ⟨j',mj',ej⟩ := leftInv mj ij
  refine ⟨_,_,comp mi' (read input (const a)),comp mj' (read input (const b)),?_⟩
  intro x y
  obtain ⟨s,e,e'⟩ := h (i x) (j y) (ia x).1 (ia x).2 (ja y).1 (ja y).2 (ne x y)
  exact ⟨s,by simp only [e,ei],by simp only [e',ej]⟩

/-- A table that acts as a prescribed map on its own range. -/
def Doubles (P : Type) [Core P] := ∀ f : P → P, Map f → ∃ d, ∀ y, rd d (rd d y) = f (rd d y)

theorem twoKeys (st : Doubles P) {a b : P} (ab : a ≠ b) (x y : P) (xa : x ≠ a) (xb : x ≠ b)
    (ya : y ≠ a) (yb : y ≠ b) (xy : x ≠ y) : ∃ s, rd s a = x ∧ rd s b = y := by
  have m : Map (fun z : P => if z = a then x else if z = x then b else if z = b then y else a) :=
    edit (teq input (const a)) _ (edit (teq input (const x)) _
      (edit (teq input (const b)) _ (const _)))
  obtain ⟨d,law⟩ := st _ m
  let In (z : P) := ∃ t, rd d t = z
  have go (z) (h : In z) : rd d z = if z = a then x else if z = x then b else if z = b then y else a := by
    obtain ⟨t,rfl⟩ := h; exact law t
  have next (z) (h : In z) : In (if z = a then x else if z = x then b else if z = b then y else a) :=
    ⟨z,go z h⟩
  have ina : In a := by
    have base : In (rd d d) := ⟨d,rfl⟩
    have fromb (h : In b) : In a := by
      have h1 := next b h
      simp only [Ne.symm ab,Ne.symm xb,ite_false,ite_true] at h1
      have h2 := next y h1
      simpa only [ya,yb,Ne.symm xy,ite_false] using h2
    have fromx (h : In x) : In a := by
      have h1 := next x h
      simp only [xa,ite_false,ite_true] at h1
      exact fromb h1
    by_cases h1 : rd d d = a
    · exact h1 ▸ base
    by_cases h2 : rd d d = x
    · exact fromx (h2 ▸ base)
    by_cases h3 : rd d d = b
    · exact fromb (h3 ▸ base)
    have h := next _ base
    simpa only [h1,h2,h3,ite_false] using h
  have inx : In x := by simpa only [ite_true] using next a ina
  have inb : In b := by simpa only [xa,ite_false,ite_true] using next x inx
  refine ⟨d,by simpa only [ite_true] using go a ina,?_⟩
  simpa only [Ne.symm ab,Ne.symm xb,ite_false,ite_true] using go b inb

theorem projections (st : Doubles P) :
    ∃ l r : P → P, Map l ∧ Map r ∧ ∀ x y, ∃ s, l s = x ∧ r s = y :=
  projections_of (a:=p) (b:=q) (fun x y xa xb ya yb xy => twoKeys st sep x y xa xb ya yb xy)

theorem joint {l r : P → P} (ml : Map l) (mr : Map r) (on : ∀ x y, ∃ s, l s = x ∧ r s = y)
    {f g : P → P} (mf : Map f) (mg : Map g) :
    ∃ j, Map j ∧ (∀ x, l (j x) = f x) ∧ ∀ x, r (j x) = g x := by
  obtain ⟨i,x,y,n,mi,inj,miss⟩ := inject (P:=P)
  have mG := condOff (tand (teq (comp ml mr) (comp mf ml)) (teq (comp mr mr) (comp mg ml))) (comp mi ml) n
  obtain ⟨h,mh,eh⟩ := back mG
  have key (z : P) : (l (r (h (i z))) = f z) ∧ r (r (h (i z))) = g z := by
    have e := eh (i z) (by
      obtain ⟨u,ul,ur⟩ := on (f z) (g z)
      obtain ⟨s,sl,sr⟩ := on z u
      exact ⟨s,by simp [sl,sr,ul,ur]⟩)
    split at e
    next c =>
      have := inj _ _ e
      rwa [this] at c
    next c => exact (miss _ e.symm).elim
  exact ⟨_,comp mr (comp mh mi),fun z => (key z).1,fun z => (key z).2⟩

section Pairing
variable {l r : P → P} (ml : Map l) (mr : Map r) (on : ∀ x y, ∃ s, l s = x ∧ r s = y)
include ml mr on
theorem select {A : P → P → Prop} (a : Test (fun z => A (l z) (r z))) :
    ∃ f, Map f ∧ ∀ x, (∃ y, A x y) → A x (f x) := by
  obtain ⟨i,x,y,n,mi,inj,miss⟩ := inject (P:=P)
  have mG := condOff a (comp mi ml) n
  obtain ⟨h,mh,eh⟩ := back mG
  refine ⟨_,comp mr (comp mh mi),?_⟩
  rintro z ⟨u,hu⟩
  obtain ⟨s,sl,sr⟩ := on z u
  have e := eh (i z) ⟨s,by simp [sl,sr,hu]⟩
  split at e
  next c =>
    have := inj _ _ e
    rwa [this] at c
  next c => exact (miss _ e.symm).elim
theorem tex {A : P → P → Prop} (a : Test (fun z => A (l z) (r z))) :
    Test (fun x => ∃ y, A x y) := by
  obtain ⟨f,mf,s⟩ := select ml mr on a
  obtain ⟨j,mj,jl,jr⟩ := joint ml mr on input mf
  apply tsame (via a mj)
  intro x
  rw [jl,jr]
  exact ⟨fun h => ⟨_,h⟩,s x⟩

/-- A pairing is injective and represented on represented maps. -/
theorem pairing : ∃ J : P → P → P, (∀ x y u v, J x y = J u v → x = u ∧ y = v) ∧
    ∀ f g, Map f → Map g → Map (fun x => J (f x) (g x)) := by
  -- `Hit y s z`: the default at `y` of the key `z` is a code with key `s`.
  let Hit (y s z : P) := z ≠ y ∧ D z y p = cell s (rd (D z y p) s)
  have mh {f g h : P → P} (a : Map f) (b : Map g) (c : Map h) :
      Test (fun x => Hit (f x) (g x) (h x)) :=
    tand (tne c a) (teq (mapD c a (const _)) (code b (read (mapD c a (const _)) b)))
  have re {s x y : P} (e : cell s x = cell s y) : x = y := by
    have := congrArg (fun z => rd z s) e
    simpa only [diag] using this
  by_cases all : ∀ y, ∃ s, ∀ z, ¬ Hit y s z
  · have t : Test (fun z => ∀ w, ¬ Hit (l z) (r z) w) := by
      apply tsame (tnot (tex ml mr on (A:=fun z w => Hit (l z) (r z) w)
        (mh (comp ml ml) (comp mr ml) mr)))
      intro z; simp
    obtain ⟨c,mc,hc⟩ := select ml mr on (A:=fun y s => ∀ w, ¬ Hit y s w) t
    refine ⟨fun x y => cell y (cell (c y) x),?_,?_⟩
    · intro x y u v e
      by_cases h : y = v
      · subst h; exact ⟨re (re e),rfl⟩
      · have g := congrArg (fun z => rd z y) e
        simp only [diag] at g
        have g' : cell (c y) x = D v y p := g.trans (off (Ne.symm h) _ _)
        refine (hc y (all y) v ⟨Ne.symm h,?_⟩).elim
        rw [← g',diag]
    · exact fun f g mf mg => code mg (code (comp mc mg) mf)
  · have : ∃ y0, ∀ s, ∃ z, Hit y0 s z := by
      apply Classical.byContradiction
      intro no
      apply all
      intro y
      apply Classical.byContradiction
      intro no'
      apply no
      refine ⟨y,fun s => Classical.byContradiction fun b => no' ⟨s,fun z hz => b ⟨z,hz⟩⟩⟩
    obtain ⟨y0,hy⟩ := this
    obtain ⟨g,mg,hg⟩ := select ml mr on (A:=fun s z => Hit y0 s z) (mh (const _) ml mr)
    have hg := fun s => hg s (hy s)
    let f (s : P) := D (g s) y0 p
    have mf : Map f := mapD mg (const _) (const _)
    have ff (s : P) : f s = cell s (rd (f s) s) := (hg s).2
    obtain ⟨h,mh',eh⟩ := inverse mf
    let τ (s : P) := g (h (f s))
    have mτ : Map τ := comp mg (comp mh' mf)
    have τn (s : P) : τ s ≠ y0 := (hg _).1
    have τf (s : P) : D (τ s) y0 p = f s := eh s
    have τc (s t : P) (e : f s = f t) : τ s = τ t := by simp only [τ,e]
    obtain ⟨i,a,b,n,mi,inj,miss⟩ := inject (P:=P)
    let ν (x y : P) := if i x = rd (f y) y then D a b p else i x
    have νi (x u y : P) (e : ν x y = ν u y) : x = u := by
      simp only [ν] at e
      split at e <;> split at e
      next p1 p2 => exact inj _ _ (p1.trans p2.symm)
      next => exact (miss _ e.symm).elim
      next => exact (miss _ e).elim
      next => exact inj _ _ e
    have νn (x y : P) : ν x y ≠ rd (f y) y := by
      simp only [ν]
      split
      next h' => exact fun e => miss x (h'.trans e.symm)
      next h' => exact h'
    refine ⟨fun x y => cell (τ y) (cell y (ν x y)),?_,?_⟩
    · intro x y u v e
      have e : cell (τ y) (cell y (ν x y)) = cell (τ v) (cell v (ν u v)) := e
      have fe : f y = f v := by
        have g := congrArg (fun z => rd z y0) e
        exact ((τf y).symm.trans (off (τn y) _ _)).trans (g.trans ((off (τn v) _ _).trans (τf v)))
      rw [τc _ _ fe] at e
      have e := re e
      by_cases h' : y = v
      · subst h'; exact ⟨νi _ _ _ (re e),rfl⟩
      · have g := congrArg (fun z => rd z y) e
        simp only [diag] at g
        refine (νn x y ?_).elim
        rw [g,fe,ff v]
        exact off (Ne.symm h') _ _
    · intro a' b' ma mb
      have mν : Map (fun x => ν (a' x) (b' x)) :=
        edit (teq (comp mi ma) (read (comp mf mb) mb)) _ (comp mi ma)
      exact code (comp mτ mb) (code mb mν)

theorem toWorld : ∃ W : Internal.World P, W.p = p ∧ W.q = q ∧ W.rd = rd ∧ W.Map = Map := by
  obtain ⟨J,inj,mJ⟩ := pairing ml mr on
  obtain ⟨h,mh,eh⟩ := back (mJ _ _ ml mr)
  have both (x y : P) : l (h (J x y)) = x ∧ r (h (J x y)) = y := by
    obtain ⟨s,e1,e2⟩ := on x y
    exact inj _ _ _ _ (eh _ ⟨s,by rw [e1,e2]⟩)
  exact ⟨{
    p := p
    q := q
    sep := sep
    pair := J
    l := fun z => l (h z)
    r := fun z => r (h z)
    left := fun x y => (both x y).1
    right := fun x y => (both x y).2
    cell := cell
    rd := rd
    diag := diag
    diff := diff
    idem := idem
    Map := Map
    input := input
    const := const
    comp := comp
    projL := comp ml mh
    projR := comp mr mh
    join := mJ _ _
    code := code
    read := read
    collapse := fun m => off0 p q sep _ m
    inverse := inverse },rfl,rfl,rfl,rfl⟩
end Pairing
end
end Seven
#print axioms Seven.toWorld
