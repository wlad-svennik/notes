import Small
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]

variable [Slices P]
theorem selector {X : P → Prop} (a : Test X) {A : P → P → Prop}
    (b : Test (fun z => A (l z) (r z))) (s : Small X)
    (c : ∀ x, X x → Small (A x)) : Small (fun y => ∃ x, X x ∧ A x y) := by
  let G (x u : P) := B u k ∧ ∀ y, (X x ∧ A x y) → B u y
  have m : Test (fun z => G (l z) (r z)) := by
    apply tand
    · exact tb projR (const _)
    · apply tall
      apply timp
      · apply tand
        · exact via a (ml projL)
        · apply tsame (via b (join (ml projL) projR))
          intro t;rw [left,right]
      · exact tb (mr projL) projR
  obtain ⟨g,mg,h⟩ := select (A:=G) m
  have good (x) : G x (g x) := by
    apply h
    by_cases i : X x
    · obtain ⟨u,t⟩ := c x i
      obtain ⟨v,e,f⟩ := enlarge u
      exact ⟨v,e,fun y w => f y (t y w.2)⟩
    · exact ⟨tag k,has_k _,fun _ w => (i w.1).elim⟩
  exact collect s mg (fun x => (good x).1) (fun x e y f => (good x).2 y ⟨e,f⟩)

omit [Slices P] in
theorem shift : ∃ d : P, ∀ x, sh d x ≠ k := by
  have : ∃ d : P, d ≠ r (k : P) := by
    by_cases e : (p : P) = r (k : P)
    · exact ⟨q,fun f => sep (P:=P) (e.trans f.symm)⟩
    · exact ⟨p,e⟩
  obtain ⟨d,h⟩ := this
  exact ⟨d,fun x e => h ((right x d).symm.trans (congrArg r e))⟩

/-- A field bound, a reader, and a distinguished result. -/
def Sat (z x : P) := B (l z) x ∧ rd (l (r z)) x = r (r z)
omit [Slices P] in
theorem sat_small (z : P) : Small (Sat z) := ⟨_,fun _ h => h.1⟩
omit [Slices P] in
theorem tsat {f g : P → P} (a : Map f) (b : Map g) :
    Test (fun x => Sat (f x) (g x)) :=
  tand (tb (ml a) b) (teq (read (ml (mr a)) b) (mr (mr a)))

/-- The same bound on *codes* works for every represented subset.
    Its choice precedes the predicate Y. -/
theorem storage {X : P → Prop} (sx : Small X) :
    ∃ e, ∀ Y : P → Prop, Test Y → (∀ x, Y x → X x) → ∃ c, B e c ∧ ∀ x, Sat c x ↔ Y x := by
  obtain ⟨a,h⟩ := sx.union (bound (tag yes))
  obtain ⟨u,hu⟩ := h yes (.inr (has_x _))
  obtain ⟨w,hw⟩ := h k (.inr (has_k _))
  have ne : rd a u ≠ rd a w := by rw [hu,hw];exact distinct
  obtain ⟨d,st⟩ := Slices.store (const a)
  obtain ⟨e,he⟩ := image (bound d) (join (const a) (join input (const (rd a u))))
  refine ⟨e,?_⟩
  intro Y m sub
  obtain ⟨s,hs,eq⟩ := Slice.subset st const u w ne Y
    ⟨_,mif m (const u) (const w),fun _ => ⟨fun i => ite_eq_left i,fun i => ite_eq_right i⟩⟩
  refine ⟨pair a (pair s (rd a u)),he _ ⟨s,hs,rfl⟩,?_⟩
  intro x
  simp only [Sat,left,right]
  refine ⟨fun i => (eq _ i.1).mpr i.2,?_⟩
  intro i
  have b := h _ (.inl (sub x i))
  exact ⟨b,(eq _ b).mp i⟩

theorem encode {X : P → Prop} (s : Small X) (m : Test X) :
    ∃ c, ∀ x, Sat c x ↔ X x := by
  obtain ⟨_,f⟩ := storage s
  obtain ⟨z,_,e⟩ := f X m (fun _ t => t)
  exact ⟨z,e⟩

omit [Slices P] in
theorem tfalse : Test (fun _ : P => False) := const _
omit [Slices P] in
theorem ttrue : Test (fun _ : P => True) := const _
#print axioms storage
#print axioms selector
end
end Internal
