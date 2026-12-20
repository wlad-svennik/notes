import Simple
namespace PointModel
open RawModel Gate42
noncomputable section
open Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
variable (n : ¬ Generated 2)

def le (u v : V n) := u = d n u v v
def test (P : V n → Prop) := ∃ f g, rep n f ∧ rep n g ∧ ∀ t, P t ↔ f t = g t
def code := (model n).code

theorem testEq {f g} (hf : rep n f) (hg : rep n g) : test n (fun t => f t = g t) :=
  ⟨f,g,hf,hg,fun _ => Iff.rfl⟩

theorem branch {P} (h : test n P) {i j} (hi : rep n i) (hj : rep n j) :
    rep n (fun t => if P t then i t else j t) := by
  obtain ⟨f,g,p,q,t⟩ := h
  obtain ⟨b,e⟩ := selector n p q hi hj
  refine ⟨b,fun x => ?_⟩
  simp only [e,t x]
theorem testPre {P f} (h : test n P) (k : rep n f) : test n (fun t => P (f t)) := by
  obtain ⟨g,j,p,q,a⟩ := h
  exact ⟨_,_,composition n p k,composition n q k,fun t => a (f t)⟩
theorem testNot {P} (h : test n P) : test n (fun t => ¬ P t) := by
  refine ⟨_,_,branch n h (constant n (mk n vp)) (constant n (mk n hp)),constant n (mk n hp),?_⟩
  intro t
  by_cases p : P t <;> simp [p,distinct n]
theorem testAnd {P T} (h : test n P) (k : test n T) : test n (fun t => P t ∧ T t) := by
  obtain ⟨f,g,p,q,a⟩ := h
  obtain ⟨u,v,r,s,b⟩ := k
  refine ⟨_,_,pairRep n (pairRep n p p) r,pairRep n (pairRep n q q) s,?_⟩
  intro t
  change P t ∧ T t ↔ (model n).code (f t) (u t) = (model n).code (g t) (v t)
  rw [a,b]
  constructor
  · rintro ⟨e,l⟩; rw [e,l]
  · intro e
    have d := congrArg (fun z => (model n).left ((model n).left z)) e
    have c := congrArg (model n).read e
    exact ⟨by simpa only [(model n).fst] using d, by simpa only [(model n).snd] using c⟩

theorem symmetric (x y z : V n) : d n x y z = d n y x z :=
  collapse n x y (constant n z)
theorem antisym {x y} (h : le n x y) (k : le n y x) : x = y := by
  by_cases e : x=y
  · exact e
  · exact h.trans (((off n x y e y x).trans (symmetric n x y x)).trans k.symm)

theorem minimize {g} (h : rep n g) :
    ∃ f, rep n f ∧ ∀ x, (∃ y, f x = g (code n x y)) ∧ ∀ t, le n (f x) (g (code n x t)) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨_,composition n (bestRep n b) (pairRep n (identity n) (identity n)),?_⟩
  intro x
  obtain ⟨⟨y,k⟩,l⟩ := minimum n b (pr n x x)
  constructor
  · exact ⟨y,k.trans (hb _)⟩
  · intro t
    unfold le
    rw [← hb (code n x t)]
    exact l t

theorem two : ∃ v w, v ≠ w ∧ le n v w := by
  obtain ⟨f,_,e⟩ := minimize n (represented n 1)
  let v := f (mk n pt)
  have h (j : V n) : le n v j := by
    have a : le n v ((model n).read ((model n).code (mk n pt) j)) := (e (mk n pt)).2 j
    rwa [(model n).snd] at a
  by_cases g : v = mk n vp
  · exact ⟨v,mk n hp,fun q => distinct n (g.symm.trans q),h _⟩
  · exact ⟨v,mk n vp,g,h _⟩
theorem testExists {P} (h : test n P) : test n (fun t => ∃ y, P (code n t y)) := by
  obtain ⟨v,w,ne,k⟩ := two n
  obtain ⟨f,q,m⟩ := minimize n (branch n h (constant n v) (constant n w))
  refine ⟨f,_,q,constant n v,?_⟩
  intro t
  obtain ⟨⟨y,s⟩,l⟩ := m t
  dsimp only at s l ⊢
  by_cases b : P (code n t y)
  · rw [ite_eq_left b] at s
    exact ⟨fun _ => s,fun _ => ⟨y,b⟩⟩
  · rw [ite_eq_right b] at s
    constructor
    · rintro ⟨u,g⟩
      have e := l u
      rw [ite_eq_left g,s] at e
      exact False.elim (ne (antisym n k e))
    · intro a
      exact False.elim (ne (a.symm.trans s))

/-- A witness returned by the new quantifier attains a minimal value.
    On a binary test it therefore satisfies the test whenever possible. -/
theorem skolem {P} (h : test n P) :
    ∃ f, rep n f ∧ ∀ x, (∃ y, P (code n x y)) → P (code n x (f x)) := by
  obtain ⟨v,w,ne,k⟩ := two n
  obtain ⟨b,hb⟩ := branch n h (constant n v) (constant n w)
  refine ⟨_,post n (pairRep n (identity n) (identity n)) (Q b.val),?_⟩
  rintro x ⟨y,e⟩
  let c := pr n x x
  let u := ev n (Q b.val) c
  have a : le n (ev n b.val (code n x u)) (ev n b.val (code n x y)) :=
    ordering n b c y
  change P (code n x u)
  apply Classical.byContradiction
  intro g
  simp only [hb,ite_eq_right g,ite_eq_left e] at a
  exact ne (antisym n k a)

theorem selection {f} (P) (t : test n P) (r : ∀ x y, P (code n x y) ↔ f x = y) :
    rep n f := by
  obtain ⟨g,h,e⟩ := skolem n t
  have s : f = g := funext (fun x => (r x _).mp (e x ⟨f x,(r x _).mpr rfl⟩))
  exact s.symm ▸ h

theorem decode {P} (h : test n P) :
    ∃ m k, ∀ s, (model n).S s → (P s ↔ R n s k = R n s m) := by
  obtain ⟨m,e⟩ := (model n).marker (projection n)
  obtain ⟨k,q⟩ := storage n _ (branch n h (constant n m) (constant n (pr n m m)))
  refine ⟨m,k,fun s hs => ?_⟩
  have t : R n s k = R n s (if P s then m else pr n m m) := q s hs
  rw [t]
  by_cases b : P s
  · rw [ite_eq_left b];exact iff_of_true b rfl
  · rw [ite_eq_right b,dist]
    exact iff_of_false b (Ne.symm (e s))

theorem decision {P} (h : test n P) :
    (model n).Large P ∨ (model n).Large (fun s => ¬ P s) := by
  obtain ⟨m,e⟩ := (model n).marker (projection n)
  exact (model n).decides P m e (storage n _ (branch n h (constant n m) (constant n (pr n m m))))

theorem below (s : V n) (hs : (model n).S s) (t : V n) :
    le n (R n s t) s ∧ R n s t ≠ s := by
  obtain ⟨c,rfl⟩ := hs
  let A := model n
  let p := A.H c
  let f := fun u : V n => if u = p then t else c
  have pf : rep n f := by
    obtain ⟨a,g⟩ := branch n (testEq n (identity n) (constant n p)) (constant n t) (constant n c)
    refine ⟨a,fun x => ?_⟩
    rw [g]
    by_cases eq : x = p <;> simp only [f,eq,ite_true,ite_false]
  obtain ⟨k,hk⟩ := storage n f pf
  obtain ⟨w,b⟩ := A.inter (A.inter (A.frequent k) (A.frequent c)) (A.nonprincipal p)
  obtain ⟨z,hz⟩ := A.sample w
  obtain ⟨⟨e1,e2⟩,ne⟩ := b (A.H z) ⟨z,rfl⟩ hz
  have z1 := hk (A.H z) ⟨z,rfl⟩
  unfold f at z1
  rw [ite_eq_right ne] at z1
  have t1 : A.H k = p := e1.symm.trans (z1.trans e2)
  have p1 := hk p ⟨c,rfl⟩
  unfold f at p1
  rw [ite_eq_left (rfl : p = p)] at p1
  have t2 : A.r (A.H k) k = A.r p t := by rw [t1,p1]
  have v : A.r (A.H k) k ≠ A.H k := A.strict k
  have u : A.D (A.r (A.H k) k) (A.H k) p = A.r (A.H k) k := A.lower k p
  rw [t2,t1] at v u
  exact ⟨u.symm,v⟩
end
#print axioms skolem
#print axioms selection
#print axioms testExists
#print axioms decode
#print axioms decision
#print axioms below
end PointModel
