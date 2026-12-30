import Definable
/- Consequences of uniform storage, copied from the 145-state proof. -/
namespace Slice
variable {X : Type} (T pair : X → X → X)
def B (a z : X) := ∃ y, T a y = z
def C (d t v : X) := ∃ u, B T d u ∧ T u t = v
def Total (d v : X) := ∃ t, C T d t v

def Stores (D : (X → X) → Prop) (f : X → X) (d : X) :=
  ∀ t g, D g → ∃ s, B T d s ∧ ∀ v, C T d t v → T s v = T (f v) (g v)

variable {T pair} {D : (X → X) → Prop}
variable {f : X → X} {d k m a b p : X}

/-- Formula (3). A separate choice of constant action suffices for each value. -/
theorem move (st : Stores T D f d) (consts : ∀ z, D (fun _ => z))
    {v z : X} (hv : Total T d v) (hz : B T (f v) z) : C T d v z := by
  obtain ⟨t,ht⟩ := hv
  obtain ⟨y,rfl⟩ := hz
  obtain ⟨s,hs,law⟩ := st t _ (consts y)
  exact ⟨s,hs,law v ht⟩

theorem inhabited (T : X → X → X) (d : X) : ∃ v, Total T d v :=
  ⟨_,d,_,⟨d,rfl⟩,rfl⟩

theorem anchor (st : Stores T D f d) (consts : ∀ z, D (fun _ => z))
    (step : ∀ v, v ≠ k → B T (f v) k) (fa : f k = a) :
    ∀ z, B T a z → C T d k z := by
  have hk : Total T d k := by
    obtain ⟨v,hv⟩ := inhabited T d
    by_cases e : v = k
    · exact e ▸ hv
    · exact ⟨v,move st consts hv (step v e)⟩
  intro z hz
  exact move st consts hk (fa.symm ▸ hz)

/-- One range covers both coordinates with their choices independent. -/
theorem coordinates (st : Stores T D f d)
    (choose2 : ∀ x y : X, ∃ g, D g ∧ g k = x ∧ g m = y)
    {t : X} (hk : C T d t k) (hm : C T d t m)
    {x y : X} (hx : B T (f k) x) (hy : B T (f m) y) :
    ∃ s, B T d s ∧ T s k = x ∧ T s m = y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  obtain ⟨g,hg,eg,fg⟩ := choose2 u v
  obtain ⟨s,hs,e⟩ := st t g hg
  refine ⟨s,hs,?_,?_⟩
  · rw [e k hk,eg]
  · rw [e m hm,fg]

/-- The large-factor case of the product bound. Only one point outside
    the two triggers is needed in each factor. -/
theorem product (st : Stores T D f d) (consts : ∀ z, D (fun _ => z))
    (choose2 : ∀ x y : X, ∃ g, D g ∧ g k = x ∧ g m = y)
    (fa : f k = a) (fb : f m = b)
    (extraA : ∃ x, B T a x ∧ x ≠ k ∧ x ≠ m)
    (extraB : ∃ x, B T b x ∧ x ≠ k ∧ x ≠ m)
    (step : ∀ v, v ≠ k → v ≠ m → B T (f v) k ∧ B T (f v) m) :
    ∀ x y, B T a x → B T b y → ∃ s, B T d s ∧ T s k = x ∧ T s m = y := by
  obtain ⟨t,ht,tk,tm⟩ : ∃ t, Total T d t ∧ t ≠ k ∧ t ≠ m := by
    obtain ⟨v,hv⟩ := inhabited T d
    by_cases e : v = k
    · obtain ⟨x,hx,xk,xm⟩ := extraA
      have h : B T (f v) x := by rw [e,fa]; exact hx
      exact ⟨x,⟨v,move st consts hv h⟩,xk,xm⟩
    by_cases e' : v = m
    · obtain ⟨x,hx,xk,xm⟩ := extraB
      have h : B T (f v) x := by rw [e',fb]; exact hx
      exact ⟨x,⟨v,move st consts hv h⟩,xk,xm⟩
    exact ⟨v,hv,e,e'⟩
  have hk := move st consts ht (step t tk tm).1
  have hm := move st consts ht (step t tk tm).2
  intro x y hx hy
  exact coordinates st choose2 hk hm (fa.symm ▸ hx) (fb.symm ▸ hy)

/-- Each first coordinate survives deletion of an arbitrary single code. -/
theorem eraseOne (D0 A : X → Prop) (readX readY : X → X)
    (u v : X) (ne : u ≠ v)
    (cv : ∀ x, A x → ∀ y, y = u ∨ y = v →
      ∃ s, D0 s ∧ readX s = x ∧ readY s = y) (r : X) :
    ∀ x, A x → ∃ s, D0 s ∧ s ≠ r ∧ readX s = x := by
  intro x hx
  obtain ⟨s,hs,sx,sy⟩ := cv x hx u (.inl rfl)
  by_cases hr : s = r
  · obtain ⟨w,hw,wx,wy⟩ := cv x hx v (.inr rfl)
    exact ⟨w,hw,fun e => ne (sy.symm.trans ((congrArg readY (hr.trans e.symm)).trans wy)),wx⟩
  · exact ⟨s,hs,hr,sx⟩

theorem imageExcept (st : Stores T D f d) (consts : ∀ z, D (fun _ => z))
    (step : ∀ v, v ≠ k → B T (f v) k) (fa : f k = a)
    (h : X → X) (eqh : ∀ v, v ≠ k → T (f v) p = h v) :
    ∃ s, B T d s ∧ ∀ x, B T a x → x ≠ k → T s x = h x := by
  obtain ⟨s,hs,law⟩ := st k _ (consts p)
  exact ⟨s,hs,fun x hx hn => (law x (anchor st consts step fa x hx)).trans (eqh x hn)⟩

/-- All nonexceptional fibres are covered by one image of a product. -/
theorem collection (st : Stores T D f d) (consts : ∀ z, D (fun _ => z))
    (step : ∀ v, v ≠ k → B T (f v) k) (fa : f k = a) :
    ∀ x, B T a x → ∀ y, B T (f x) y →
      ∃ s v, B T d s ∧ B T a v ∧ T s v = y := by
  intro x hx y hy
  have ht : Total T d x := ⟨k,anchor st consts step fa x hx⟩
  obtain ⟨s,hs,w⟩ := move st consts ht hy
  exact ⟨s,x,hs,hx,w⟩

/-- Formula (4). The same d works for every admissible predicate. -/
theorem subset (st : Stores T D (fun _ => a) d) (consts : ∀ z, D (fun _ => z))
    (u w : X) (ne : T a u ≠ T a w) (Y : X → Prop)
    (test : ∃ g, D g ∧ ∀ x, (Y x → g x = u) ∧ (¬ Y x → g x = w)) :
    ∃ s, B T d s ∧ ∀ x, B T a x → (Y x ↔ T s x = T a u) := by
  obtain ⟨t,ht⟩ := inhabited T d
  obtain ⟨g,hg,h⟩ := test
  obtain ⟨s,hs,law⟩ := st t g hg
  refine ⟨s,hs,?_⟩
  intro x hx
  rw [law x (move st consts ht hx)]
  by_cases e : Y x
  · rw [(h x).1 e]
    exact ⟨fun _ => rfl,fun _ => e⟩
  · rw [(h x).2 e]
    exact ⟨fun hx => (e hx).elim,fun bad => (ne bad.symm).elim⟩

end Slice
namespace Internal
open World
class Slices (P : Type) [World P] : Prop where
  store : ∀ {f : P → P}, Map f → ∃ d, Slice.Stores rd Map f d
end Internal
