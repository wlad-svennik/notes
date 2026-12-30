import Bisim
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]
variable [Slices P]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- Two ways of ensuring that a represented iteration never cycles.
    One suffices. All conditions are restricted to the chosen field. -/
structure Seed (P : Type) [World P] where
  b : P
  origin : P
  S : P → P
  ms : Map S
  zero : Sat b origin
  step : ∀ x, Sat b x → Sat b (S x)
  progress : ((∀ x, Sat b x → S x ≠ origin) ∧
              (∀ x y, Sat b x → Sat b y → S x=S y → x=y)) ∨
    ∃ R : P → P → Prop, Test (fun z => R (l z) (r z)) ∧
      (∀ x, Sat b x → ¬ R x x) ∧ (∀ x, Sat b x → R x (S x)) ∧
      (∀ x y, Sat b x → Sat b y → R x y → R x (S y))

namespace Seed
variable (s : Seed P)
def Closed (u : P) := ∀ x, Sat u x → Sat u (s.S x)
def Num (x : P) := Sat s.b x ∧ ∀ u, Sat u s.origin → s.Closed u → Sat u x
def Lt (x y : P) := ∀ u, Sat u (s.S x) → s.Closed u → Sat u y
omit [Slices P] in
theorem tnum : Test s.Num := by
  unfold Num Closed
  have t {f : P → P} (m : Map f) : Map (fun x => s.S (f x)) := comp s.ms m
  with_reducible repeat' first | exact input | exact const _ | apply ml | apply mr | apply t | apply tsat | apply tand | apply timp | apply tall
omit [Slices P] in
theorem tlt : Test (fun z : P => s.Lt (l z) (r z)) := by
  unfold Lt Closed
  have t {f : P → P} (m : Map f) : Map (fun x => s.S (f x)) := comp s.ms m
  with_reducible repeat' first | exact input | exact const _ | apply ml | apply mr | apply t | apply tsat | apply tand | apply timp | apply tall
omit [Slices P] in
theorem small : Small s.Num := (sat_small s.b).mono (fun _ i => i.1)
omit [Slices P] in
theorem z : s.Num s.origin := ⟨s.zero,fun _ h _ => h⟩
omit [Slices P] in
theorem succ {x} (h : s.Num x) : s.Num (s.S x) :=
  ⟨s.step x h.1,fun u a b => b _ (h.2 u a b)⟩
theorem least {x : P} (i : Sat s.b x) {U} (t : Test U) (a : U x)
    (c : ∀ y, Sat s.b y → U y → U (s.S y)) :
    ∃ u, Sat u x ∧ s.Closed u ∧ ∀ y, Sat u y → U y := by
  obtain ⟨u,e⟩ := encode (a:=l s.b) (Y:=fun t => Sat s.b t ∧ U t)
    (fun _ i => i.1.1) (tand (tsat (const _) input) t)
  refine ⟨u,(e _).mpr ⟨i,a⟩,?_,fun y h => ((e _).mp h).2⟩
  intro y h
  obtain ⟨f,g⟩ := (e _).mp h
  exact (e _).mpr ⟨s.step y f,c y f g⟩

theorem inductionN {U} (t : Test U) (a : U s.origin) (c : ∀ y, s.Num y → U y → U (s.S y)) :
    ∀ x, s.Num x → U x := by
  obtain ⟨u,i,j,h⟩ := s.least s.zero (tand s.tnum t) ⟨s.z,a⟩
    (fun y _ hy => ⟨s.succ hy.1,c y hy.1 hy.2⟩)
  exact fun x hx => (h x (hx.2 u i j)).2

omit [Slices P] in
theorem first (x : P) : s.Lt x (s.S x) := fun _ h _ => h
omit [Slices P] in
theorem nextLt {x y} (h : s.Lt x y) : s.Lt x (s.S y) := fun u a c => c _ (h u a c)
theorem either {x y} (hx : Sat s.b x)
    (h : ∀ u, Sat u x → s.Closed u → Sat u y) : x=y ∨ s.Lt x y := by
  obtain ⟨u,i,j,g⟩ := s.least hx
    (tor (teq (const x) input) (rel (R:=s.Lt) s.tlt (const x) input)) (.inl rfl)
    (by rintro _ _ (rfl|e);exact .inr (s.first _);exact .inr (s.nextLt e))
  exact g _ (h _ i j)

theorem cmp {x y} (hx : s.Num x) (hy : s.Num y) : s.Lt x y ∨ x=y ∨ s.Lt y x := by
  let U (z) := s.Lt z y ∨ z=y ∨ s.Lt y z
  have m : Test U := tor (rel (R:=s.Lt) s.tlt input (const y))
    (tor (teq input (const y)) (rel (R:=s.Lt) s.tlt (const y) input))
  have b : U s.origin := by
    rcases s.either s.zero hy.2 with e|e
    · exact .inr (.inl e)
    · exact .inl e
  refine s.inductionN m b ?_ _ hx
  rintro t ht (e|rfl|e)
  · rcases s.either (s.succ ht).1 e with i|i
    · exact .inr (.inl i)
    · exact .inl i
  · exact .inr (.inr (s.first _))
  · exact .inr (.inr (s.nextLt e))

theorem no_lt {x} (h : s.Num x) : ¬ s.Lt x s.origin := by
  intro e
  rcases s.progress with ⟨n,_⟩|⟨R,m,irr,start,step⟩
  · obtain ⟨u,i,j,g⟩ := s.least (s.succ h).1 (tne input (const s.origin))
      (n _ h.1) (fun t w _ => n t w)
    exact g _ (e u i j) rfl
  · obtain ⟨u,i,j,g⟩ := s.least (s.succ h).1 (rel (R:=R) m (const x) input)
      (start x h.1) (fun t w => step _ t h.1 w)
    exact irr _ h.1 (g _ (h.2 u (e u i j) j))

theorem order {x y} (h : s.Num x) (hy : s.Num y) :
    s.Lt x (s.S y) ↔ s.Lt x y ∨ x=y := by
  refine ⟨?_,by rintro (e|rfl);exact s.nextLt e;exact s.first _⟩
  intro e
  rcases s.progress with ⟨_,injS⟩|⟨R,m,irr,start,step⟩
  · let U (t : P) := ∃ v, Sat s.b v ∧ t=s.S v ∧ (s.Lt x v ∨ x=v)
    have mu : Test U := by
      apply tex
      exact tand (tsat (const _) projR) (tand (teq projL (comp s.ms projR))
        (tor (rel (R:=s.Lt) s.tlt (const x) projR) (teq (const _) projR)))
    have cl (t) (ht : Sat s.b t) (a : U t) : U (s.S t) := by
      refine ⟨t,ht,rfl,.inl ?_⟩
      obtain ⟨v,_,rfl,i⟩ := a
      rcases i with j|rfl
      · exact s.nextLt j
      · exact s.first _
    obtain ⟨u,i,j,f⟩ := s.least (s.succ h).1 mu ⟨x,h.1,rfl,.inr rfl⟩ cl
    obtain ⟨v,hv,eq,g⟩ := f _ (e u i j)
    have id := injS _ _ hy.1 hv eq
    subst v;exact g
  · rcases s.cmp h hy with a|a|a
    · exact .inl a
    · exact .inr a
    have i : s.Lt (s.S y) (s.S x) := by
      rcases s.either (s.succ hy).1 a with rfl|a
      · exact s.first _
      · exact s.nextLt a
    have sy := (s.succ hy).1
    obtain ⟨u,j,k,g⟩ := s.least (s.step _ sy) (rel (R:=R) m (const (s.S y)) input)
      (start _ sy) (fun t w => step _ t sy w)
    exact (irr _ sy (g _ (e u (i u j k) k))).elim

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
  have base : A s.origin := fun _ n l => (s.no_lt n l).elim
  have step (x) (h : s.Num x) (t : A x) : A (s.S x) := by
    intro y ny l
    rcases (s.order ny h).mp l with v|rfl
    · exact t _ ny v
    · exact progress _ h t
  exact progress a i (s.inductionN ma base step a i) j
end Seed

end
end Internal
#print axioms Internal.Seed.minimal
