import FromRows
namespace Z179

/-- A universe with a domain of small arguments and a class of definable predicates.
    Parameters in a predicate are read through a single point. -/
structure World where
  D : Type
  z : D
  w : D
  pair : D → D → D
  l : D → D
  r : D → D
  H : D → D
  read : D → D → Prop
  left : ∀ x y, l (pair x y) = x
  right : ∀ x y, r (pair x y) = y
  nz : w ≠ z
  hz : H z = z
  hw : H w = w
  hp : ∀ x y, H (pair x y) = pair (H x) (H y)
  Reg : (D → D) → Prop
  Test : (D → Prop) → Prop
  input : Reg (fun x => x)
  const : ∀ c, Reg (fun _ => c)
  fst : Reg l
  snd : Reg r
  proj : Reg H
  comp : ∀ {f g}, Reg f → Reg g → Reg (fun x => f (g x))
  fork : ∀ {f g}, Reg f → Reg g → Reg (fun x => pair (f x) (g x))
  mem : ∀ {f g}, Reg f → Reg g → Test (fun x => read (f x) (g x))
  equal : ∀ {f g}, Reg f → Reg g → Test (fun x => f x = g x)
  neg : ∀ {P}, Test P → Test (fun x => ¬ P x)
  conj : ∀ {P Q}, Test P → Test Q → Test (fun x => P x ∧ Q x)
  all : ∀ {P : D → D → Prop}, Test (fun x => P (l x) (r x)) → Test (fun x => ∀ y, P x y)
  substTest : ∀ {P f}, Test P → Reg f → Test (fun x => P (f x))
  code : ∀ {P}, Test P → ∃ c, ∀ x, H x = x → (read c x ↔ P x)

namespace Lift
open Z2Fixed
variable {T : V → V → Prop} (h : data.Cong T)
def st : Setoid V := ⟨T,h.refl,fun e => h.symm e,fun e k => h.trans e k⟩
abbrev D := Quotient (st h)
def u (x : V) : D h := Quotient.mk (st h) x
theorem same {x y} : u h x = u h y ↔ T x y := ⟨fun e => Quotient.exact e,fun e => Quotient.sound (s:=st h) e⟩
def ap (a : Nat) : D h → D h :=
  Quotient.lift (fun x => u h (ev a x)) (fun _ _ e => Quotient.sound (h.act a e))
def pr : D h → D h → D h :=
  Quotient.lift₂ (fun x y => u h (pair x y)) (fun _ _ _ _ e f => Quotient.sound (h.pairing e f))
def reg (g : D h → D h) := ∃ f, data.pos f ∧ ∀ x, u h (ev f x) = g (u h x)
def test (P : D h → Prop) := data.Test T (fun x => P (u h x))
theorem post (f : Nat) (g) (a : reg h g) : reg h (fun x => ap h f (g x)) := by
  obtain ⟨b,p,e⟩ := a
  obtain ⟨c,q,ec⟩ := data.compose f b p
  refine ⟨c,q,fun x => ?_⟩
  dsimp only; rw [← e]
  exact congrArg (u h) (ec x)
theorem regPair {f g} (a : reg h f) (b : reg h g) : reg h (fun x => pr h (f x) (g x)) := by
  obtain ⟨i,p,e⟩ := a
  obtain ⟨j,_,d⟩ := b
  exact ⟨CountUp.E i j,posE _ _,fun x => by dsimp only; rw [← e,← d,fork p]; rfl⟩
theorem eqTest (p : data.Separates T) (mx : data.Maximal T)
    {f g} (a : reg h f) (b : reg h g) : test h (fun x => f x = g x) := by
  obtain ⟨i,pi,e⟩ := a
  obtain ⟨j,pj,d⟩ := b
  obtain ⟨k,pk,t⟩ := Z2Fixed.Data.equal h p mx
    (show data.Map (ev i) from ⟨i,pi,fun _ => rfl⟩)
    (show data.Map (ev j) from ⟨j,pj,fun _ => rfl⟩)
  refine ⟨k,pk,fun x => ?_⟩
  dsimp only; rw [← e,← d,same]
  exact t x

def world (p : data.Separates T) (mx : data.Maximal T) : World where
  D := D h
  z := u h (v 0)
  w := u h (v 1)
  pair := pr h
  l := ap h L
  r := ap h R
  H := ap h 0
  read := fun k x => ap h 1 (pr h k x) = u h (v 0)
  left := by
    intro x y
    induction x using Quotient.ind with | _ x =>
      induction y using Quotient.ind with | _ y => exact congrArg (u h) (left x y)
  right := by
    intro x y
    induction x using Quotient.ind with | _ x =>
      induction y using Quotient.ind with | _ y => exact congrArg (u h) (right x y)
  nz := fun e => p (Quotient.exact e)
  hz := rfl
  hw := congrArg (u h) fixed1
  hp := by
    intro x y
    induction x using Quotient.ind with | _ x =>
      induction y using Quotient.ind with | _ y => exact congrArg (u h) (distr x y)
  Reg := reg h
  Test := test h
  input := by
    refine ⟨CountUp.I R (K 1),posI _ (posE _ _),fun x => ?_⟩
    rw [Z179.comp,prefixMap (by decide : 0<1),right]
  const := by
    intro c
    induction c using Quotient.ind with
    | _ x =>
      obtain ⟨a,pa,e⟩ := data.constMap x
      exact ⟨a,pa,fun y => congrArg (u h) (e y)⟩
  fst := ⟨L,posE _ _,fun _ => rfl⟩
  snd := ⟨R,posE _ _,fun _ => rfl⟩
  proj := by
    refine ⟨CountUp.I 0 (CountUp.I R (K 1)),posJ _ (posI _ (posE _ _)),fun x => ?_⟩
    rw [comp,comp,prefixMap (by decide : 0<1),right]
    rfl
  comp := by
    intro f g a b
    obtain ⟨i,pi,e⟩ := a
    obtain ⟨j,pj,d⟩ := b
    exact ⟨CountUp.I i j,posI _ pi,fun x => by dsimp only; rw [← d,← e,comp]⟩
  fork := regPair h
  mem := by
    intro f g a b
    apply eqTest h p mx (post h 1 _ (regPair h a b))
    obtain ⟨i,pi,e⟩ := data.constMap (v 0)
    exact ⟨i,pi,fun x => congrArg (u h) (e x)⟩
  equal := eqTest h p mx
  neg := fun a => Z2Fixed.Data.negated h p mx a
  conj := fun a b => Z2Fixed.Data.conjunction h p mx a b
  all := by
    intro P t
    obtain ⟨f,_,e⟩ := t
    refine ⟨Q f,posE _ _,fun x => ?_⟩
    rw [data.normalized h (q:=Q) (H:=0) fixed0 pick checkQ f x]
    have v' (y : V) : T (data.ev f (data.pair x y)) data.z ↔ P (u h x) (u h y) := by
      have k := e (pair x y)
      change T (ev f (pair x y)) (v 0) ↔ P (u h (ev L (pair x y))) (u h (ev R (pair x y))) at k
      rwa [left,right] at k
    constructor
    · intro a y
      induction y using Quotient.ind with | _ y => exact (v' y).mp (a y)
    · exact fun a y => (v' y).mpr (a _)
  substTest := by
    intro P f a b
    obtain ⟨i,_,e⟩ := a
    obtain ⟨j,pj,d⟩ := b
    refine ⟨CountUp.I i j,posJ _ pj,fun x => ?_⟩
    change T (ev (CountUp.I i j) x) (v 0) ↔ P (f (u h x))
    rw [← d,comp]
    exact e _
  code := by
    intro P t
    obtain ⟨f,_,e⟩ := t
    refine ⟨u h (v (Q f)),?_⟩
    intro x
    induction x using Quotient.ind with
    | _ x =>
      intro g
      rw [← g]
      change u h (ev 1 (pair (v (Q f)) (ev 0 x))) = u h (v 0) ↔ P (u h (ev 0 x))
      rw [codes,same]
      exact e _
end Lift
theorem universe_of_no_two (n : ¬ Gate42.Generated 2) : Nonempty World := by
  obtain ⟨T,h,p,mx⟩ := data.maximal_exists (different n) enum onto
  exact ⟨Lift.world h p mx⟩
#print axioms universe_of_no_two
end Z179
