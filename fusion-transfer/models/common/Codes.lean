import Small

namespace Internal
open World Classical
noncomputable section
variable {P : Type} [World P]
set_option maxHeartbeats 2000000
def Accept (t x : P) :=
  (l t = k ∧ r t = yes) ∨
  (l t ≠ k ∧ L (pair x (l (r t))) (r (r (r t))) = l (r (r t)))
def Sat (z x : P) := B (l z) x ∧ Accept (r z) x
def Rel (c x y : P) :=
  ∃ z, Sat (l c) z ∧ x=L2 (l (l (r c))) (r (l (r c))) z ∧
    y=L2 (l (r (r c))) (r (r (r c))) z

macro "basic_test" : tactic => `(tactic|
  with_reducible
    repeat' first | exact input | exact const _ | assumption | apply ml | apply mr | apply join | apply read | apply mL2 | apply mL | apply tb | apply teq | apply tne | apply tand | apply tor | apply tiff | apply tnot | apply timp | apply tall | apply tex)

theorem tsat {f g : P → P} (a : Map f) (b : Map g) :
    Test (fun x => Sat (f x) (g x)) := by
  unfold Sat Accept;basic_test
theorem trel {f g h : P → P} (a : Map f) (b : Map g) (c : Map h) :
    Test (fun x => Rel (f x) (g x) (h x)) := by
  unfold Rel Sat Accept;basic_test <;> first | exact comp a projL | exact comp b projL | exact comp c projL
theorem sat_small (z : P) : Small (Sat z) := (bound (l z)).mono (fun _ h => h.1)
theorem shift : ∃ d : P, ∀ x, sh d x ≠ k := by
  obtain ⟨d,h⟩ := other (r (k : P))
  exact ⟨d,fun x e => h ((right x d).symm.trans (congrArg r e))⟩
theorem rel {R : P → P → Prop} (m : Test (fun z => R (l z) (r z)))
    {f g : P → P} (a : Map f) (b : Map g) : Test (fun x => R (f x) (g x)) :=
  binaryTest (g:=R) m a b

/-- A definable section of a cover identifies the field with a subfield
    of one bound. The index set may contain unused points. -/
theorem chart {A : P → Prop} (s : Small A) :
    ∃ a i f, Map i ∧ Map f ∧ ∀ x, A x → B a (i x) ∧ f (i x)=x := by
  obtain ⟨a,f,m,u⟩ := s
  obtain ⟨i,n,v⟩ := select (A:=fun x y => B a y ∧ f y=x)
    (tand (tb (const _) projR) (teq (comp m projR) projL))
  exact ⟨a,i,f,n,m,fun x h => v x (u x h)⟩

variable [Slices P]
/-- Every definable predicate restricted to a bound has a code.
    The covering bound and decoder of codes are chosen first. -/
theorem storage (a : P) :
    ∃ e f, Map f ∧ ∀ Y : P → Prop, Test Y →
      ∃ z, B e z ∧ ∀ x, Sat (f z) x ↔ B a x ∧ Y x := by
  by_cases many : ∃ u v, rd a u ≠ rd a v
  · obtain ⟨u,v,ne⟩ := many
    obtain ⟨d,st⟩ := fixed a
    obtain ⟨w,m⟩ := xin d p
    refine ⟨d,_,join (const a) (join (const yes) (join (const w) (join (const (rd a u)) input))),?_⟩
    intro Y t
    obtain ⟨s,hs,h⟩ := st w (mif (via t projL) (const u) (const v))
    refine ⟨s,hs,?_⟩
    intro x
    simp only [Sat,Accept,left,right,distinct,false_and,false_or]
    apply and_congr_right
    intro b
    unfold L
    rw [h _ (move (st p) m b),left,left]
    by_cases i : Y x <;> simp [i,Ne.symm ne,distinct]
  · refine ⟨tag yes,_,join (const a) (join (const k) input),?_⟩
    intro Y _
    refine ⟨bit (Y (rd a p)),?_,?_⟩
    · unfold bit;split;exact has_x _;exact has_k _
    intro x
    simp only [Sat,Accept,left,right,ne_eq,not_true_eq_false,false_and,or_false,true_and]
    apply and_congr_right
    rintro ⟨u,rfl⟩
    have h : rd a u=rd a p := Classical.byContradiction (fun n => many ⟨u,p,n⟩)
    rw [h]
    by_cases e : Y (rd a p) <;> simp [bit,e,Ne.symm distinct]

theorem encode {Y : P → Prop} {a : P} (s : ∀ x, Y x → B a x) (t : Test Y) :
    ∃ c, ∀ x, Sat c x ↔ Y x := by
  obtain ⟨_,_,_,h⟩ := storage a
  obtain ⟨_,_,e⟩ := h Y t
  exact ⟨_,fun x => (e x).trans ⟨And.right,fun i => ⟨s x i,i⟩⟩⟩

theorem relations (a b : P) {R : P → P → Prop}
    (m : Test (fun z => R (l z) (r z))) :
    ∃ c, ∀ x y, Rel c x y ↔ B a x ∧ B b y ∧ R x y := by
  obtain ⟨e,h,w,i,j,u⟩ := cover a b
  let f := L2 h i
  let g := L2 w j
  have mf : Map f := mL2 (const h) (const i) input
  have mg : Map g := mL2 (const w) (const j) input
  obtain ⟨t,v⟩ := encode (Y:=fun z => B e z ∧ B a (f z) ∧ B b (g z) ∧ R (f z) (g z))
    (fun _ e => e.1) (tand (tb (const _) input)
      (tand (tb (const _) mf) (tand (tb (const _) mg) (rel (R:=R) m mf mg))))
  refine ⟨pair t (pair (pair h i) (pair w j)),?_⟩
  intro x y
  simp only [Rel,left,right,v]
  constructor
  · rintro ⟨z,⟨_,hz⟩,rfl,rfl⟩;exact hz
  · rintro ⟨i1,i2,m⟩
    obtain ⟨z,hz,rfl,rfl⟩ := u _ _ i1 i2
    exact ⟨z,⟨hz,i1,i2,m⟩,rfl,rfl⟩
end
end Internal
#print axioms Internal.storage
#print axioms Internal.relations
