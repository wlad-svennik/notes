import Bisim
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]
variable [Slices P]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/- The two-step range is small by Collection. It need not be a
   one-step range, so use its actual subset code as the inductive field. -/
structure Seed (P : Type) [World P] where
  d : P
  b : P
  nz : ∀ x, sh d x ≠ k
  zero : Sat b k
  step : ∀ x, Sat b x → Sat b (sh d x)
theorem seed : Nonempty (Seed P) := by
  obtain ⟨d,nz⟩ := shift (P:=P)
  obtain ⟨a,st⟩ := Slices.store (mtag (join input (const d)))
  let X := fun x => ∃ u, B a u ∧ B u x
  have sm : Small X := selector (A:=B) (tb (const a) input) (tb projL projR)
    (bound a) (fun _ _ => bound _)
  have test : Test X := tex (A:=fun x u => B a u ∧ B u x)
    (tand (tb (const _) projR) (tb projR projL))
  obtain ⟨b,e⟩ := encode sm test
  have total (x) : X x → Slice.Total rd a x := by
    rintro ⟨u,i,t,h⟩
    exact ⟨t,u,i,h⟩
  have step (x) (hx : X x) (y) (hy : B (tag (sh d x)) y) : Sat b y := by
    obtain ⟨s,i,g⟩ := Slice.move st const (total x hx) hy
    exact (e _).mpr ⟨s,i,x,g⟩
  have z := step _ ⟨rd a p,⟨p,rfl⟩,p,rfl⟩ _ (has_k _)
  exact ⟨⟨d,b,nz,z,fun x i => step x ((e x).mp i) _ (has_x _)⟩⟩

namespace Seed
variable (s : Seed P)
def S (x : P) := sh s.d x
def Closed (u : P) := ∀ x, Sat u x → Sat u (s.S x)
def Num (x : P) := Sat s.b x ∧ ∀ u, Sat u k → s.Closed u → Sat u x
def Lt (x y : P) := ∀ u, Sat u (s.S x) → s.Closed u → Sat u y
omit [Slices P] in
theorem tnum : Test s.Num := by unfold Num Closed S sh;point_test
omit [Slices P] in
theorem tlt : Test (fun z : P => s.Lt (l z) (r z)) := by
  unfold Lt Closed S sh;point_test
omit [Slices P] in
theorem small : Small s.Num := (sat_small s.b).mono (fun _ i => i.1)
omit [Slices P] in
theorem z : s.Num k := ⟨s.zero,fun _ h _ => h⟩
omit [Slices P] in
theorem succ {x} (h : s.Num x) : s.Num (s.S x) :=
  ⟨s.step x h.1,fun u a b => b _ (h.2 u a b)⟩
theorem least {x : P} (i : Sat s.b x) {U} (t : Test U) (a : U x)
    (c : ∀ y, Sat s.b y → U y → U (s.S y)) :
    ∃ u, Sat u x ∧ s.Closed u ∧ ∀ y, Sat u y → U y := by
  obtain ⟨u,e⟩ := encode ((sat_small s.b).mono (Y:=fun t => Sat s.b t ∧ U t)
    (fun _ i => i.1)) (tand (tsat (const _) input) t)
  refine ⟨u,(e _).mpr ⟨i,a⟩,?_,fun y h => ((e _).mp h).2⟩
  intro y h
  obtain ⟨f,g⟩ := (e _).mp h
  exact (e _).mpr ⟨s.step y f,c y f g⟩

theorem inductionN {U} (t : Test U) (a : U k) (c : ∀ y, s.Num y → U y → U (s.S y)) :
    ∀ x, s.Num x → U x := by
  obtain ⟨u,i,j,h⟩ := s.least s.zero (tand s.tnum t) ⟨s.z,a⟩
    (fun y _ hy => ⟨s.succ hy.1,c y hy.1 hy.2⟩)
  exact fun x hx => (h x (hx.2 u i j)).2

theorem no_lt {x} (h : s.Num x) : ¬ s.Lt x k := by
  obtain ⟨u,i,j,g⟩ := s.least (s.succ h).1 (tne input (const k))
    (s.nz x) (fun _ _ _ => s.nz _)
  exact fun v => g k (v u i j) rfl
omit [Slices P] in
theorem first (x : P) : s.Lt x (s.S x) := fun _ h _ => h
omit [Slices P] in
theorem nextLt {x y} (h : s.Lt x y) : s.Lt x (s.S y) := fun u a c => c _ (h u a c)
theorem order {x} (h : s.Num x) (y) : s.Lt x (s.S y) ↔ s.Lt x y ∨ x=y := by
  let U (t : P) := ∃ v, t=s.S v ∧ (s.Lt x v ∨ x=v)
  have m : Test U := by
    apply tex
    exact tand (teq projL (join projR (const _)))
      (tor (rel (R:=s.Lt) s.tlt (const x) projR) (teq (const _) projR))
  have cl (t) (_ : Sat s.b t) (ht : U t) : U (s.S t) := by
    refine ⟨t,rfl,.inl ?_⟩
    obtain ⟨v,rfl,i⟩ := ht
    rcases i with j|rfl
    · exact s.nextLt j
    · exact s.first _
  obtain ⟨u,i,j,f⟩ := s.least (s.succ h).1 m ⟨x,rfl,.inr rfl⟩ cl
  constructor
  · intro e
    obtain ⟨v,eq,g⟩ := f _ (e u i j)
    have id : y=v := (inj eq).1
    subst v;exact g
  · rintro (e|rfl)
    · exact s.nextLt e
    · exact s.first _

theorem minimal (U) (m : Test U) : Minimal s.Num (fun x y => s.Lt y x) U := by
  rintro ⟨a,i,j⟩
  apply Classical.byContradiction
  intro bad
  have progress (x) (nx : s.Num x) (v : ∀ y, s.Num y → s.Lt y x → ¬ U y) :
      ¬ U x := fun w => bad ⟨x,nx,w,v⟩
  let A (x : P) := ∀ y, s.Num y → s.Lt y x → ¬ U y
  have ma : Test A := by
    apply tall
    exact timp (via s.tnum projR) (timp (rel (R:=s.Lt) s.tlt projR projL) (tnot (via m projR)))
  have base : A k := fun _ n l => (s.no_lt n l).elim
  have step (x) (h : s.Num x) (t : A x) : A (s.S x) := by
    intro y ny l
    rcases (s.order ny x).mp l with v|rfl
    · exact t _ ny v
    · exact progress _ h t
  exact progress a i (s.inductionN ma base step a i) j
#print axioms minimal
end Seed

end
end Internal
