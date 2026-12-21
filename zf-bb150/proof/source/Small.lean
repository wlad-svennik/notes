import Tests
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]

theorem ml {f : P → P} (h : Map f) : Map (fun x => l (f x)) := comp projL h
theorem mr {f : P → P} (h : Map f) : Map (fun x => r (f x)) := comp projR h
theorem inj {a b c d : P} (e : pair a b = pair c d) : a=c ∧ b=d := by
  have i := congrArg l e
  have j := congrArg r e
  rw [left,left] at i
  rw [right,right] at j
  exact ⟨i,j⟩

def B (u x : P) := ∃ t, rd u t = x
def Small (X : P → Prop) := ∃ u, ∀ x, X x → B u x
def tag (x : P) := pair p x
def sh (d x : P) := pair x d
theorem tb {a b : P → P} (u : Map a) (v : Map b) :
    Test (fun x => B (a x) (b x)) :=
  tex (A:=fun x t => rd (a x) t = b x) (teq (read (comp u projL) projR) (comp v projL))
theorem mtag {f : P → P} (h : Map f) : Map (fun x => tag (f x)) := join (const _) h
theorem has_k (x : P) : B (tag x) k := ⟨q,kill x⟩
theorem has_x (x : P) : B (tag x) x := ⟨p,diag _ _⟩
theorem bound (u : P) : Small (B u) := ⟨u,fun _ h => h⟩
theorem singleton (x : P) : Small (fun y => y=x) := ⟨tag x,fun _ e => e.symm ▸ has_x x⟩
theorem Small.mono {X Y : P → Prop} (s : Small X) (e : ∀ x, Y x → X x) : Small Y := by
  obtain ⟨u,f⟩ := s
  exact ⟨u,fun x h => f x (e x h)⟩

def Hull (f : P → P) (d : P) := ∀ x, B d x → ∀ y, B (f x) y → B d y
theorem hull {f : P → P} (m : Map f) : ∃ d, Hull f d := by
  obtain ⟨d,e,h⟩ := store m
  refine ⟨d,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  obtain ⟨z,r⟩ := h (const y)
  exact ⟨_,r x⟩
theorem enlarge (a : P) : ∃ b, B b k ∧ ∀ x, B a x → B b x := by
  let f (x : P) := if x=k then a else tag k
  have m : Map f := mif (teq input (const k)) (const a) (const _)
  obtain ⟨b,h⟩ := hull m
  have bk : B b k := by
    by_cases e : rd b k = k
    · exact ⟨_,e⟩
    · exact h _ ⟨k,rfl⟩ k (by simp only [f,ite_eq_right e];exact has_k _)
  exact ⟨b,bk,by simpa only [f,ite_true] using h k bk⟩

theorem trigger {a : P} (ak : B a k) {g} (mg : Map g) (ok : ∀ x, B (g x) k) :
    ∃ d, (∀ x, B a x → B d x) ∧
      ∀ x, B d x → x ≠ k → ∀ y, B (g x) y → B d y := by
  let f (x : P) := if x=k then a else g x
  have m : Map f := mif (teq input (const k)) (const a) mg
  obtain ⟨d,h⟩ := hull m
  have i : B d k := by
    apply h (rd d k) ⟨k,rfl⟩
    unfold f; split
    · exact ak
    · exact ok _
  exact ⟨d,by simpa only [f,ite_true] using h k i,fun x e u => by
    simpa only [f,ite_eq_right u] using h x e⟩

theorem Small.union {X Y : P → Prop} (sx : Small X) (sy : Small Y) :
    Small (fun x => X x ∨ Y x) := by
  obtain ⟨a,e⟩ := sx
  obtain ⟨b,f⟩ := sy
  obtain ⟨c,u,g⟩ := enlarge a
  obtain ⟨d,v,h⟩ := enlarge b
  by_cases z : ∃ x, B c x ∧ x ≠ k
  · obtain ⟨x,bx,nx⟩ := z
    let r (t : P) := if t=x then d else tag k
    have mr : Map r := mif (teq input (const x)) (const d) (const _)
    have ok (y) : B (r y) k := by unfold r;split; exact v;exact has_k _
    obtain ⟨w,i,j⟩ := trigger u mr ok
    have q := j x (i x bx) nx
    simp only [r,ite_true] at q
    exact ⟨w,fun y s => s.elim (fun k => i y (g y (e y k))) (fun k => q y (h y (f y k)))⟩
  · refine ⟨d,?_⟩
    rintro y (s|s)
    · have ey : y=k := by exact Classical.byContradiction fun n => z ⟨y,g y (e y s),n⟩
      rw [ey]; exact v
    · exact h y (f y s)

theorem collect {X : P → Prop} {Y : P → P → Prop} (sx : Small X)
    {g} (mg : Map g) (ok : ∀ x, B (g x) k)
    (covers : ∀ x, X x → ∀ y, Y x y → B (g x) y) :
    Small (fun y => ∃ x, X x ∧ Y x y) := by
  obtain ⟨a,h⟩ := sx
  obtain ⟨b,t,s⟩ := enlarge a
  obtain ⟨d,v,w⟩ := trigger t mg ok
  apply ((bound d).union (bound (g k))).mono
  rintro y ⟨x,hx,hy⟩
  have z := covers x hx y hy
  by_cases e : x=k
  · subst x;exact .inr z
  · exact .inl (w x (v x (s x (h x hx))) e y z)

theorem image {X : P → Prop} (sx : Small X) {f} (mf : Map f) :
    Small (fun y => ∃ x, X x ∧ y = f x) :=
  collect sx (mtag mf) (fun _ => has_k _) (by rintro _ _ _ rfl;exact has_x _)

theorem product {X Y : P → Prop} (sx : Small X) (sy : Small Y) :
    Small (fun t => ∃ x, X x ∧ ∃ y, Y y ∧ t = pair x y) := by
  obtain ⟨b,hb⟩ := sy
  -- A bound for each slice can be selected uniformly by a first-order test.
  let A (x u : P) := B u k ∧ ∀ y, B b y → B u (pair x y)
  have a : Test (fun z => A (l z) (r z)) := by
    unfold A
    apply tand
    · exact tb projR (const _)
    · apply tall
      exact timp (tb (const _) projR) (tb (mr projL) (join (ml projL) projR))
  obtain ⟨g,mg,ok⟩ := select (A:=A) a
  have allg (x) : A x (g x) := by
    apply ok x
    obtain ⟨w,e⟩ := image (bound b) (join (const x) input)
    obtain ⟨u,i,j⟩ := enlarge w
    exact ⟨u,i,fun y by' => j _ (e _ ⟨y,by',rfl⟩)⟩
  apply collect sx mg (fun x => (allg x).1)
  rintro x _ _ ⟨y,hy,rfl⟩
  exact (allg x).2 y (hb y hy)
#print axioms product
end
end Internal
