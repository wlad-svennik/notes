import FromRows
namespace Z155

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
  val : D → D → D
  inj : D → D
  left : ∀ x y, l (pair x y) = x
  right : ∀ x y, r (pair x y) = y
  nz : w ≠ z
  hz : ∃ t, H t = z
  packed : ∀ x, H (inj x) ≠ z
  Reg : (D → D) → Prop
  Test : (D → Prop) → Prop
  input : Reg (fun x => x)
  const : ∀ c, Reg (fun _ => c)
  fst : Reg l
  snd : Reg r
  proj : Reg H
  comp : ∀ {f g}, Reg f → Reg g → Reg (fun x => f (g x))
  fork : ∀ {f g}, Reg f → Reg g → Reg (fun x => pair (f x) (g x))
  lookup : ∀ {f g}, Reg f → Reg g → Reg (fun x => val (f x) (g x))
  shift : Reg inj
  equal : ∀ {f g}, Reg f → Reg g → Test (fun x => f x = g x)
  neg : ∀ {P}, Test P → Test (fun x => ¬ P x)
  conj : ∀ {P Q}, Test P → Test Q → Test (fun x => P x ∧ Q x)
  all : ∀ {P : D → D → Prop}, Test (fun x => P (l x) (r x)) → Test (fun x => ∀ y, P x y)
  substTest : ∀ {P f}, Test P → Reg f → Test (fun x => P (f x))
  store : ∀ {f}, Reg f → ∃ k, ∀ x, val k (H (inj x)) = f (H x)
  mark : ∀ {P}, Test P → ∃ f, Reg f ∧ ∀ x, f x = z ↔ P x
  select : ∀ {P : D → D → Prop}, Test (fun t => P (l t) (r t)) →
    ∃ g, Reg g ∧ ∀ x, (∃ y, P x y ∧ g x = H y) ∨ (g x = z ∧ ¬∃ y, P x y)

open Positive155 (L posE posI posJ Q R)
namespace Lift
variable {marker : V}
open Z2Fixed
variable {T : V → V → Prop} (h : (mkData marker).Cong T)
def st : Setoid V := ⟨T,h.refl,fun e => h.symm e,fun e k => h.trans e k⟩
abbrev D := Quotient (st h)
def u (x : V) : D h := Quotient.mk (st h) x
theorem same {x y} : u h x = u h y ↔ T x y := ⟨fun e => Quotient.exact e,fun e => Quotient.sound (s:=st h) e⟩
def ap (a : Nat) : D h → D h :=
  Quotient.lift (fun x => u h (ev a x)) (fun _ _ e => Quotient.sound (h.act a e))
def pr : D h → D h → D h :=
  Quotient.lift₂ (fun x y => u h (pair x y)) (fun _ _ _ _ e f => Quotient.sound (h.pairing e f))
def reg (g : D h → D h) := ∃ f, (mkData marker).pos f ∧ ∀ x, u h (ev f x) = g (u h x)
def test (P : D h → Prop) := (mkData marker).Test T (fun x => P (u h x))
theorem post (f : Nat) (g) (a : reg h g) : reg h (fun x => ap h f (g x)) := by
  obtain ⟨b,p,e⟩ := a
  obtain ⟨c,q,ec⟩ := (mkData marker).compose f b p
  refine ⟨c,q,fun x => ?_⟩
  dsimp only; rw [← e]
  exact congrArg (u h) (ec x)
theorem regPair {f g} (a : reg h f) (b : reg h g) : reg h (fun x => pr h (f x) (g x)) := by
  obtain ⟨i,p,e⟩ := a
  obtain ⟨j,_,d⟩ := b
  exact ⟨Gate42.pn i j,posE _ _,fun x => by dsimp only; rw [← e,← d,fork p]; rfl⟩
theorem eqTest (p : (mkData marker).Separates T) (mx : (mkData marker).Maximal T)
    {f g} (a : reg h f) (b : reg h g) : test h (fun x => f x = g x) := by
  obtain ⟨i,pi,e⟩ := a
  obtain ⟨j,pj,d⟩ := b
  obtain ⟨k,pk,t⟩ := Z2Fixed.Data.equal h p mx
    (show (mkData marker).Map (ev i) from ⟨i,pi,fun _ => rfl⟩)
    (show (mkData marker).Map (ev j) from ⟨j,pj,fun _ => rfl⟩)
  refine ⟨k,pk,fun x => ?_⟩
  dsimp only; rw [← e,← d,same]
  exact t x

set_option maxHeartbeats 1500000

/-- An arbitrary payload passes a successful test and vanishes otherwise.
    This uses a marker for which every extension of T identifying it
    with zero is universal. In particular the result holds even for payloads that
    are not logical truth values. -/
theorem selectG (mx : (mkData marker).Maximal T) (simple : Simple marker T) {P : D h → D h → Prop}
    (hf : test h (fun t => P (ap h LL t) (ap h 0 t))) :
    ∃ g, reg h g ∧ ∀ x, (∃ y, P x y ∧ g x = ap h 1 y) ∨ (g x = u h hz ∧ ¬∃ y, P x y) := by
  obtain ⟨i,pi,e⟩ := hf
  have mi : (mkData marker).Map (ev i) := ⟨i,pi,fun _ => rfl⟩
  have mr : (mkData marker).Map (ev 0) := ⟨Gate42.an 0 ident,posJ 0 posIdent,fun x => (comp 0 posIdent x).trans (congrArg (ev 0) (ident_ok x))⟩
  obtain ⟨j,pj,g⟩ := mi.test_any ((mkData marker).map_const (v 0)) mr
  let a := Gate42.an (Q j) dupName
  refine ⟨ap h a,⟨a,posI _ (posE _ _),fun _ => rfl⟩,?_⟩
  intro z'
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z'
  let b := pair x x
  have testVal (y : V) :
      (P (u h x) (u h y) → u h (ev j (pair b y)) = u h y) ∧
      (¬P (u h x) (u h y) → u h (ev j (pair b y)) = u h (v 0)) := by
    have t := e (pair b y)
    change T (ev i (pair b y)) (v 0) ↔
      P (u h (ev LL (pair (pair x x) y))) (u h (Z155.D x x y)) at t
    rw [getL,diagonal] at t
    have eq := (mkData marker).split_any h mx simple
      (ev i (pair b y)) (v 0) y
    have gj : ev j (pair b y) = (mkData marker).test (ev i (pair b y)) (v 0) (Z155.D x x y) := g _
    rw [diagonal] at gj
    rw [gj]
    exact ⟨fun v' => (same h).mpr (eq.1 (t.mpr v')),
      fun v' => (same h).mpr (eq.2 (mt t.mp v'))⟩
  have ea : ap h a (u h x) = u h (ev (Q j) b) := by
    change u h (ev (Gate42.an (Q j) dupName) x) = _
    rw [comp _ (posE _ _),dup_ok]
  obtain ⟨y,ey⟩ := pick j b
  by_cases r : P (u h x) (u h y)
  · refine .inl ⟨u h y,r,?_⟩
    exact ea.trans ((congrArg (u h) ey).trans (congrArg (ap h 1) ((testVal y).1 r)))
  · have z : T (ev (Q j) b) hz := by
      rw [ey]
      exact h.act 1 ((same h).mp ((testVal y).2 r))
    have zeros := (normalized h j b).mp z
    have eq := ea.trans ((same h).mpr z)
    by_cases t : ∃ k, P (u h x) k
    · obtain ⟨c,hc⟩ := t
      obtain ⟨w,rfl⟩ := Quotient.exists_rep c
      refine .inl ⟨_,hc,?_⟩
      have fz := ((testVal w).1 hc).symm.trans ((same h).mpr (zeros w))
      exact eq.trans (congrArg (ap h 1) fz.symm)
    · exact .inr ⟨eq,t⟩

theorem notZero {x} (e : u h (ev 1 x) = u h hz) : u h x = u h (v 0) := by
  have k : T (Z155.D (ev 1 x) hz x) (Z155.D hz hz x) :=
    h.act 0 (h.pairing (h.pairing ((same h).mp e) (h.refl _)) (h.refl _))
  rw [erase,diagonal] at k
  exact (same h).mpr (h.symm k)

theorem regConst (c : D h) : reg h (fun _ => c) := by
  induction c using Quotient.ind with
  | _ x =>
    obtain ⟨a,pa,e⟩ := (mkData marker).constMap x
    exact ⟨a,pa,fun y => congrArg (u h) (e y)⟩

include h in
theorem existsD (p : (mkData marker).Separates T) : ∃ d, ∀ x, ¬ T (pair x d) (v 0) := by
  let a := ev L (v 0)
  have leftEq {x d} (e : T (pair x d) (v 0)) : T x a := by
    have k : T (ev L (pair x d)) a := h.act L e
    rwa [left] at k
  by_cases k : T (pair a a) (v 0)
  · obtain ⟨d,nd⟩ : ∃ d, ¬T a d := by
      by_cases e : T a (v 0)
      · exact ⟨marker,fun r => p (h.trans (h.symm r) e)⟩
      · exact ⟨v 0,e⟩
    refine ⟨d,fun x e => nd ?_⟩
    have r := h.trans (h.pairing (h.symm (leftEq e)) (h.refl d)) (h.trans e (h.symm k))
    have proj (y) : T (Z155.D a d y) y := by
      have w : T (Z155.D a d y) (Z155.D a a y) := h.act 0 (h.pairing r (h.refl y))
      rwa [diagonal] at w
    have c := collapse a d ident
    rw [ident_ok,ident_ok] at c
    have t := proj a
    rw [c] at t
    exact h.trans (h.symm t) (proj _)
  · exact ⟨a,fun x e => k (h.trans (h.pairing (h.symm (leftEq e)) (h.refl a)) e)⟩

def world (p : (mkData marker).Separates T) (mx : (mkData marker).Maximal T) (simple : Simple marker T)
    (d : V) (nd : ∀ x, ¬ T (pair x d) (v 0)) : World where
  D := D h
  z := u h hz
  w := u h (ev 1 marker)
  pair := fun x y => pr h (pr h x x) y
  l := ap h LL
  r := ap h 0
  H := ap h 1
  val := fun k x => ap h 0 (pr h k x)
  inj := fun x => pr h x (u h d)
  left := by
    intro x y
    induction x using Quotient.ind with | _ x =>
      induction y using Quotient.ind with | _ y => exact congrArg (u h) (getL x y)
  right := by
    intro x y
    induction x using Quotient.ind with | _ x =>
      induction y using Quotient.ind with | _ y => exact congrArg (u h) (diagonal x y)
  nz := fun e => p ((same h).mp (notZero h (x:=marker) e))
  hz := ⟨u h (v 0),rfl⟩
  packed := by
    intro x
    induction x using Quotient.ind with | _ x =>
      exact fun e => nd x ((same h).mp (notZero h (x:=pair x d) e))
  Reg := reg h
  Test := test h
  input := ⟨ident,posIdent,fun x => congrArg (u h) (ident_ok x)⟩
  const := by
    intro c
    induction c using Quotient.ind with
    | _ x =>
      obtain ⟨a,pa,e⟩ := (mkData marker).constMap x
      exact ⟨a,pa,fun y => congrArg (u h) (e y)⟩
  fst := ⟨LL,posI _ posL,fun _ => rfl⟩
  proj := ⟨1,(by decide : 0 < 1),fun _ => rfl⟩
  snd := by
    refine ⟨Gate42.an 0 ident,posJ _ posIdent,fun x => ?_⟩
    rw [comp 0 posIdent,ident_ok]
    rfl
  comp := by
    intro f g a b
    obtain ⟨i,pi,e⟩ := a
    obtain ⟨j,pj,d⟩ := b
    exact ⟨Gate42.an i j,posI _ pi,fun x => by dsimp only; rw [← d,← e,comp i pj]⟩
  fork := fun a b => regPair h (regPair h a a) b
  lookup := fun a b => post h 0 _ (regPair h a b)
  shift := regPair h ⟨ident,posIdent,fun x => congrArg (u h) (ident_ok x)⟩ (regConst h (u h d))
  equal := eqTest h p mx
  neg := fun a => Z2Fixed.Data.negated h p mx a
  conj := fun a b => Z2Fixed.Data.conjunction h p mx a b
  all := by
    intro P t
    obtain ⟨f,_,e⟩ := t
    have qm : (mkData marker).Map (ev (Gate42.an (Q f) dupName)) :=
      ⟨Gate42.an (Q f) dupName,posI _ (posE _ _),fun _ => rfl⟩
    obtain ⟨j,q,k⟩ := Z2Fixed.Data.equal h p mx qm ((mkData marker).map_const hz)
    refine ⟨j,q,fun x => (k x).trans ?_⟩
    change T (ev (Gate42.an (Q f) dupName) x) hz ↔ _
    rw [comp _ (posE _ _),dup_ok]
    have nq : T (ev (Q f) (pair x x)) hz ↔ ∀ y, T (ev f (pair (pair x x) y)) (v 0) :=
      normalized h f (pair x x)
    rw [nq]
    have v' (y : V) : T (ev f (pair (pair x x) y)) (v 0) ↔ P (u h x) (u h y) := by
      have k := e (pair (pair x x) y)
      change T (ev f (pair (pair x x) y)) (v 0) ↔ P (u h (ev LL (pair (pair x x) y))) (u h (Z155.D x x y)) at k
      rwa [getL,diagonal] at k
    constructor
    · intro a y
      induction y using Quotient.ind with | _ y => exact (v' y).mp (a y)
    · exact fun a y => (v' y).mpr (a _)
  substTest := by
    intro P f a b
    obtain ⟨i,_,e⟩ := a
    obtain ⟨j,pj,d⟩ := b
    refine ⟨Gate42.an i j,posJ _ pj,fun x => ?_⟩
    change T (ev (Gate42.an i j) x) (v 0) ↔ P (f (u h x))
    rw [← d,comp i pj]
    exact e _
  store := by
    intro f t
    obtain ⟨i,pi,e⟩ := t
    refine ⟨u h (v (R i)),?_⟩
    intro x
    induction x using Quotient.ind with
    | _ x =>
      change u h (ev 0 (pair (v (R i)) (ev 1 (pair x d)))) = f (u h (ev 1 x))
      rw [codes,e]
  mark := by
    intro P t
    obtain ⟨i,pi,e⟩ := t
    refine ⟨fun x => ap h 1 (ap h i x),post h 1 (ap h i) ⟨i,pi,fun _ => rfl⟩,?_⟩
    intro y
    obtain ⟨x,rfl⟩ := Quotient.exists_rep y
    refine Iff.trans ?_ (e x)
    exact ⟨fun k => (same h).mp (notZero h (x:=ev i x) k),
      fun k => (same h).mpr (h.act 1 k)⟩
  select := selectG h mx simple
end Lift
theorem universe_of_no_two (n : ¬ Gate42.Generated 2) : Nonempty World := by
  obtain ⟨marker,T,h,p,mx,sp⟩ := maximalMarked n
  obtain ⟨d,nd⟩ := Lift.existsD h p
  exact ⟨Lift.world h p mx sp d nd⟩
#print axioms universe_of_no_two
end Z155
