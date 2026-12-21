import Maximal
import Definable

namespace Internal
open World
class Labels (P : Type) [World P] : Prop where
  reader : ∀ d : P, ∀ {f : P → P}, Map f → ∃ e, rd e d = p ∧
    ∀ y, rd e (rd d y) = f (rd d y)
end Internal

namespace FusionModel.Sep
open Points
noncomputable section
variable (s : Sep)
def name (i : Nat) := s.π (pt i)
theorem action (i j) : s.name (ap i j) = s.lift i (s.name j) :=
  congrArg s.π (Points.action i j).symm
theorem fork (i j) (hi : 0<i) (x : s.P) :
    s.lift (Points.pr i j) x = s.pr (s.lift j x) (s.lift i x) := by
  obtain ⟨t,rfl⟩ := s.onto x
  exact congrArg s.π (forkAction hi j t)
theorem idAt (x : s.P) : s.lift ident x = x := by
  obtain ⟨t,rfl⟩ := s.onto x
  exact congrArg s.π (identAction t)
theorem raw {c} (hc : 0<c) (x : s.P) :
    s.read (s.name (Q c)) (s.read (s.name c) x) = s.lift c (s.read (s.name c) x) := by
  obtain ⟨t,rfl⟩ := s.onto x
  exact congrArg s.π (storagePoint hc t)

/-- Otherwise, knowing the value of a map at the identity point
    would determine its value at another point. -/
theorem exception : ∃ j, 0<j ∧ s.name j ≠ s.lift j (s.name ident) := by
  letI : Internal.World s.P := s.world
  let a := s.name ident
  obtain ⟨t,n⟩ := Internal.other a
  let d := s.pr a t
  obtain ⟨w,u⟩ := Internal.other (s.read (s.pr d a) t)
  obtain ⟨f,m,e,z⟩ := Internal.interpolate (Ne.symm n) d w
  change s.Map f at m
  obtain ⟨c,hc,h⟩ := m
  apply Classical.byContradiction
  intro bad
  have atId (i) (hi : 0<i) : s.name i = s.lift i a :=
    Classical.byContradiction fun ne => bad ⟨i,hi,ne⟩
  have cd := (atId c hc).trans ((h a).trans e)
  have suff : s.lift (Q c) a = s.pr (s.name c) a :=
    congrArg s.π (suffixAction hc (pt ident))
  have v := s.raw hc a
  rw [atId (Q c) (prpos _ _),suff,cd,show s.read d a = t from s.world.diag a t,h,z] at v
  exact u v.symm

/-- Prescribe a point and action independently. The exceptional graph
    point can be edited without affecting the action on any input. -/
theorem prescribe (d : s.P) {f} (m : s.Map f) :
    ∃ c, 0<c ∧ s.name c = d ∧ ∀ x, s.lift c x = f x := by
  classical
  letI : Internal.World s.P := s.world
  obtain ⟨j,_,ne⟩ := s.exception
  let g := Points.pr ident j
  have pg : 0<g := prpos _ _
  have ng : s.name g = s.pr (s.name j) (s.name ident) :=
    congrArg s.π (pairPoint identPos j).symm
  have outside (x) : s.lift g x ≠ s.name g := by
    rw [ng,s.fork ident j identPos,s.idAt]
    intro e
    have b := Internal.inj (P:=s.P) (a:=s.lift j x) (b:=x)
      (c:=s.name j) (d:=s.name ident) e
    exact ne (b.1.symm.trans (congrArg (s.lift j) b.2))
  have h := Internal.mif (Internal.teq Internal.World.input (Internal.World.const (s.name g)))
    (Internal.World.const d) (s.world.comp (f:=f) m s.world.projR)
  change s.Map _ at h
  obtain ⟨i,_,hi⟩ := h
  refine ⟨ap i g,argPos _ pg,by rw [s.action,hi];simp,?_⟩
  intro x
  have co : s.lift (ap i g) x = s.lift i (s.lift g x) := by
    obtain ⟨b,rfl⟩ := s.onto x
    exact congrArg s.π (compAction i pg b)
  rw [co,hi]
  simp only [ite_eq_right (outside x)]
  rw [s.fork ident j identPos,s.idAt]
  exact congrArg f (s.world.right _ _)

theorem labels : @Internal.Labels s.P s.world := by
  refine @Internal.Labels.mk s.P s.world ?_
  intro d f m
  obtain ⟨c,hc,rfl,h⟩ := s.prescribe d m
  exact ⟨s.name (Q c),congrArg s.π (storageZero hc),
    fun y => (s.raw hc y).trans (h _)⟩
end
end FusionModel.Sep
#print axioms FusionModel.Sep.prescribe
#print axioms FusionModel.Sep.labels
