import Orbit

namespace Internal
open World Classical
noncomputable section
variable {P : Type} [World P]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def Edge (a b c x y : P) := B a x ∧ B b y ∧ Rel c x y
def Matching (a b c : P) :=
  ∀ x y u v, Edge a b c x y → Edge a b c u v → (x=u ↔ y=v)
def Emb (a b c : P) := Matching a b c ∧ ∀ x, B a x → ∃ y, Edge a b c x y
def Le (a b : P) := ∃ c, Emb a b c

theorem tedge {a b c x y : P → P} (ma : Map a) (mb : Map b) (mc : Map c)
    (mx : Map x) (my : Map y) : Test (fun z => Edge (a z) (b z) (c z) (x z) (y z)) :=
  tand (tb ma mx) (tand (tb mb my) (trel mc mx my))
macro "edge_test" : tactic => `(tactic|
  with_reducible
    repeat' first | exact input | exact const _ | assumption | apply ml | apply mr | apply join | apply read | apply tedge | apply tb | apply teq | apply tne | apply tand | apply tor | apply tiff | apply tnot | apply timp | apply tall | apply tex)
theorem tmatch : Test (fun z : P => Matching (l z) (l (r z)) (r (r z))) := by
  unfold Matching;edge_test
theorem tm {a b c : P → P} (i : Map a) (j : Map b) (h : Map c) :
    Test (fun z => Matching (a z) (b z) (c z)) :=
  tsame (via tmatch (join i (join j h))) (fun _ => by rw [left,right,left,right])
theorem temb : Test (fun z : P => Emb (l z) (l (r z)) (r (r z))) := by
  unfold Emb; apply tand tmatch;edge_test
theorem te {a b c : P → P} (i : Map a) (j : Map b) (h : Map c) :
    Test (fun z => Emb (a z) (b z) (c z)) :=
  tsame (via temb (join i (join j h))) (fun _ => by rw [left,right,left,right])
theorem tle : Test (fun z : P => Le (l z) (r z)) := by
  unfold Le; apply tex;exact te (ml projL) (mr projL) projR

variable [Slices P]
/-- Without an inductive seed, strict definable orders on any subfield
    have maximal elements. Otherwise choice would give a progressive orbit. -/
theorem maximal (no : ¬ Nonempty (Seed P)) {d : P} {A : P → Prop} {R : P → P → Prop}
    (dom : ∀ x, A x → B d x) (ta : Test A) (tr : Test (fun z => R (l z) (r z)))
    (ne : ∃ x, A x) (irr : ∀ x, ¬ R x x)
    (trans : ∀ x y z, R x y → R y z → R x z) :
    ∃ x, A x ∧ ∀ y, A y → ¬ R x y := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,hb⟩ := encode dom ta
  obtain ⟨f,m,s⟩ := select (A:=fun x y => A y ∧ R x y) (tand (via ta projR) tr)
  have step (x) (h : Sat b x) : Sat b (f x) ∧ R x (f x) := by
    have good := s x (Classical.byContradiction (fun n =>
      bad ⟨x,(hb x).mp h,fun y i j => n ⟨y,i,j⟩⟩))
    exact ⟨(hb _).mpr good.1,good.2⟩
  obtain ⟨o,i⟩ := ne
  exact no ⟨⟨b,o,f,m,(hb _).mpr i,fun _ h => (step _ h).1,
    .inr ⟨R,tr,fun x _ => irr x,fun _ h => (step _ h).2,
      fun x y _ h r => trans x y _ r (step _ h).2⟩⟩⟩

/-- Mixed relations on two fixed bounds can all be indexed by a single
    bound. The decoding parameters do not depend on the relation. -/
theorem pool (a b : P) :
    ∃ d f, Map f ∧ ∀ R : P → P → Prop, Test (fun z => R (l z) (r z)) →
      ∃ s, B d s ∧ ∀ x y, Edge a b (f s) x y ↔ B a x ∧ B b y ∧ R x y := by
  obtain ⟨e,h,w,i,j,u⟩ := cover a b
  obtain ⟨d,g,mg,m⟩ := storage e
  refine ⟨d,_,join mg (const (pair (pair h i) (pair w j))),?_⟩
  intro R t
  obtain ⟨s,hs,v⟩ := m (fun z => R (L2 h i z) (L2 w j z))
    (rel (R:=R) t (mL2 (const _) (const _) input) (mL2 (const _) (const _) input))
  refine ⟨s,hs,?_⟩
  intro x y
  simp only [Edge,Rel,left,right,v]
  constructor
  · rintro ⟨i,j,z,⟨_,k⟩,rfl,rfl⟩;exact ⟨i,j,k⟩
  · rintro ⟨p,q,m⟩
    obtain ⟨z,g,rfl,rfl⟩ := u _ _ p q
    exact ⟨p,q,z,⟨g,m⟩,rfl,rfl⟩

def Sub (a b c d : P) := ∀ x y, Edge a b c x y → Edge a b d x y
omit [Slices P] in
theorem tsub (a b : P) : Test (fun z => Sub a b (l z) (r z)) := by unfold Sub;edge_test
omit [Slices P] in
theorem subtrans {a b i j k : P} (x : Sub a b i j) (y : Sub a b j k) : Sub a b i k :=
  fun _ _ e => y _ _ (x _ _ e)

theorem compareBounds (no : ¬ Nonempty (Seed P)) (a b : P) : Le a b ∨ Le b a := by
  obtain ⟨d,f,m,u⟩ := pool a b
  let R (x y : P) := Sub a b (f x) (f y) ∧ ¬ Sub a b (f y) (f x)
  have tr : Test (fun z => R (l z) (r z)) :=
    tand (rel (R:=Sub a b) (tsub a b) (comp m projL) (comp m projR))
      (tnot (rel (R:=Sub a b) (tsub a b) (comp m projR) (comp m projL)))
  let A (x) := B d x ∧ Matching a b (f x)
  have ne : ∃ i, A i := by
    obtain ⟨i,h,e⟩ := u (fun _ _ => False) (const (bit False))
    exact ⟨i,h,fun _ _ _ _ w => (((e _ _).mp w).2.2).elim⟩
  obtain ⟨i,⟨_,g⟩,maxi⟩ := maximal no (A:=A) (R:=R) (fun _ h => h.1)
    (tand (tb (const _) input) (tm (const _) (const _) m)) tr ne
    (fun _ e => e.2 e.1) (fun _ _ _ c e =>
      ⟨subtrans c.1 e.1,fun r => c.2 (subtrans e.1 r)⟩)
  by_cases total : ∀ x, B a x → ∃ y, Edge a b (f i) x y
  · exact .inl ⟨f i,g,total⟩
  by_cases onto : ∀ y, B b y → ∃ x, Edge a b (f i) x y
  · obtain ⟨c,hc⟩ := relations b a (R:=fun y x => Edge a b (f i) x y)
      (tedge (const _) (const _) (const _) projR projL)
    have e (y x) : Edge b a c y x ↔ Edge a b (f i) x y :=
      ⟨fun h => ((hc _ _).mp h.2.2).2.2,fun h =>
        ⟨h.2.1,h.1,(hc _ _).mpr ⟨h.2.1,h.1,h⟩⟩⟩
    refine .inr ⟨c,fun _ _ _ _ j k => (g _ _ _ _ ((e _ _).mp j) ((e _ _).mp k)).symm,?_⟩
    intro y h
    obtain ⟨x,t⟩ := onto _ h
    exact ⟨x,(e _ _).mpr t⟩
  obtain ⟨x,hx,nx⟩ : ∃ x, B a x ∧ ¬ ∃ y, Edge a b (f i) x y := by
    apply Classical.byContradiction;intro n;exact total fun x h => Classical.byContradiction fun t => n ⟨x,h,t⟩
  obtain ⟨y,hy,ny⟩ : ∃ y, B b y ∧ ¬ ∃ x, Edge a b (f i) x y := by
    apply Classical.byContradiction;intro n;exact onto fun y h => Classical.byContradiction fun t => n ⟨y,h,t⟩
  obtain ⟨j,hj,pj⟩ := u (fun s t => Edge a b (f i) s t ∨ (s=x ∧ t=y))
    (tor (tedge (const _) (const _) (const _) projL projR) (tand (teq projL (const _)) (teq projR (const _))))
  have add : Edge a b (f j) x y := (pj _ _).mpr ⟨hx,hy,.inr ⟨rfl,rfl⟩⟩
  have ok : Matching a b (f j) := by
    intro s t k l z w
    rcases ((pj _ _).mp z).2.2 with q|⟨rfl,rfl⟩ <;>
      rcases ((pj _ _).mp w).2.2 with e|⟨rfl,rfl⟩
    · exact g _ _ _ _ q e
    · exact ⟨by rintro rfl;exact (nx ⟨_,q⟩).elim,by rintro rfl;exact (ny ⟨_,q⟩).elim⟩
    · exact ⟨by rintro rfl;exact (nx ⟨_,e⟩).elim,by rintro rfl;exact (ny ⟨_,e⟩).elim⟩
    · exact ⟨fun _ => rfl,fun _ => rfl⟩
  exact (maxi j ⟨hj,ok⟩ ⟨fun _ _ h => (pj _ _).mpr ⟨h.1,h.2.1,.inl h⟩,
    fun h => nx ⟨y,h _ _ add⟩⟩).elim
end
end Internal
#print axioms Internal.compareBounds
