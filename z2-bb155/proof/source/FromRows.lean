import Positive
import Z2Fixed
namespace Z155
open Gate42
open Positive155
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

abbrev Pos := {n : Nat // 0 < n}
def posSet : Setoid Pos where
  r x y := Rel x.val y.val
  iseqv := ⟨fun x => refl x.property,fun {x _y} h => sym x.property h,
    fun {_x y z} h g => Positive155.trans y.property z.property h g⟩
abbrev V := Quotient posSet
def name (n : Nat) : Pos := if h : 0<n then ⟨n,h⟩ else ⟨z,zpos⟩
def v (n : Nat) : V := Quotient.mk posSet (name n)
theorem name_eq {a} (p : 0<a) : name a = ⟨a,p⟩ := dite_eq_left p
theorem ve {a b} (p : 0<a) (q : 0<b) (e : Rel a b) : v a = v b := by
  rw [v,v,name_eq p,name_eq q]
  exact Quotient.sound e
theorem existsPos (x : V) : ∃ a, 0<a ∧ v a = x := by
  induction x using Quotient.ind with
  | _ a => exact ⟨a.val,a.property,by rw [v,name_eq a.property]⟩
def ev (f : Nat) : V → V := Quotient.lift (fun x : Pos => v (an f x.val))
  (fun x y e => ve (posJ f x.property) (posJ f y.property)
    (Positive155.act y.property e f))
theorem applyAt (f : Nat) {a} (p : 0<a) : ev f (v a) = v (an f a) := by
  rw [v,name_eq p]; rfl
theorem both {a b x y} (pa : 0<a) (pb : 0<b) (e : Rel a b) (h : Rel x y)
    (py : 0<y) : Rel (pn a x) (pn b y) := by
  have k := posI x (posI 0 pa)
  have f : Rel (an (K a) x) (pn b x) := Generated.det (lawP a x b pb pa) (sym pa e)
  exact trans (posE _ _) (posE _ _)
    (trans k (posE _ _) (sym k (Positive155.prefixMap pa x)) f) (second py pb h)
def pair : V → V → V := Quotient.lift₂ (fun a b : Pos => v (pn a.val b.val))
  (fun a _b c d e h => ve (posE _ _) (posE _ _) (both a.property c.property e h d.property))
theorem pv {a b} (p : 0<a) (q : 0<b) : pair (v a) (v b) = v (pn a b) := by
  rw [v,v,name_eq p,name_eq q]; rfl
theorem mzero {x} (p : 0<x) (h : Rel 0 x) : v x = v 0 := by
  rw [v,name_eq p]; exact Quotient.sound (normalize p h)
theorem atZero {f} (p : 0<f) : ev f (v 0) = v (an f 0) := by
  have m := lawM 0 0 1 (by decide)
  have q := posJ 0 (posE (pn (an (Q 0) 1) (an 1 0)) (an 0 (pn 1 0)))
  rw [← mzero q m, applyAt _ q]
  exact (ve (posI _ p) (posJ _ q) (Positive155.act q m f)).symm

theorem comp (a) {b} (p : 0<b) (x) : ev (an a b) x = ev a (ev b x) := by
  obtain ⟨c,q,rfl⟩ := existsPos x
  rw [applyAt _ q,applyAt _ q,applyAt _ (posJ _ q)]
  exact (ve (posJ _ (posJ _ q)) (posJ _ q) (lawK a c b p)).symm
theorem fork {a} (p : 0<a) (b x) : ev (pn a b) x = pair (ev a x) (ev b x) := by
  obtain ⟨c,q,rfl⟩ := existsPos x
  rw [applyAt _ q,applyAt _ q,applyAt _ q,pv (posJ _ q) (posJ _ q)]
  exact (ve (posE _ _) (posJ _ q) (lawF b c a p)).symm
theorem prefixMap {a} (p : 0<a) (x) : ev (K a) x = pair (v a) x := by
  obtain ⟨b,q,rfl⟩ := existsPos x
  rw [pv p q,applyAt _ q]
  exact ve (posJ _ q) (posE _ _) (Positive155.prefixMap p b)
theorem posL : 0 < L := posJ 0 (posI 0 (by decide : 0<1))
theorem left (x y : V) : ev L (pair x y) = x := by
  obtain ⟨a,p,rfl⟩ := existsPos x
  obtain ⟨b,q,rfl⟩ := existsPos y
  have t : 0<1 := by decide
  rw [L,comp 0 (posI 0 t),prefixMap t,pv p q,pv t (posE _ _),applyAt _ (posE _ _)]
  exact ve (posJ _ (posE _ _)) p (lawD 0 b a p)

theorem constantMap (x : V) : ∃ a : Nat, 0<a ∧ ∀ t, ev a t = x := by
  obtain ⟨a,p,rfl⟩ := existsPos x
  exact ⟨an L (K a),posI _ posL,fun t => by rw [comp L (posI 0 p),prefixMap p,left]⟩

abbrev hz := ev 1 (v 0)
def D (x y t : V) := ev 0 (pair (pair x y) t)
theorem diagonal (x t : V) : D x x t = t := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨a,q,rfl⟩ := existsPos t
  rw [D,pv p p,pv (posE _ _) q,applyAt _ (posE _ _)]
  exact (ve q (posJ _ (posE _ _)) (pass p (refl p) a)).symm
abbrev ident := an 0 (K (pn 1 1))
theorem posIdent : 0 < ident := posJ 0 (posI 0 (posE _ _))
theorem ident_ok (x) : ev ident x = x := by
  rw [ident,comp 0 (posI 0 (posE 1 1)),prefixMap (posE 1 1),← pv (by decide : 0<1) (by decide : 0<1)]
  exact diagonal _ _
abbrev LL := an L L
theorem getL (x y) : ev LL (pair (pair x x) y) = x := by rw [LL,comp L posL,left,left]
abbrev dupName := pn ident ident
theorem dup_ok (x) : ev dupName x = pair x x := by rw [dupName,fork posIdent,ident_ok]
theorem collapse (x y : V) (f) : D x y (ev f x) = D x y (ev f y) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨b,q,rfl⟩ := existsPos y
  rw [D,D,applyAt _ p,applyAt _ q,pv p q,pv (posE _ _) (posJ _ p),
    pv (posE _ _) (posJ _ q),applyAt _ (posE _ _),applyAt _ (posE _ _)]
  exact ve (posJ _ (posE _ _)) (posJ _ (posE _ _)) (lawB f b c p)
theorem codes (a : Nat) (d x : V) : ev 0 (pair (v (R a)) (ev 1 (pair x d))) = ev a (ev 1 x) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨b,q,rfl⟩ := existsPos d
  rw [pv p q,applyAt _ (posE _ _),pv (posE _ _) (posJ _ (posE _ _)),
    applyAt _ (posE _ _),← comp a (by decide : 0<1) (v c),applyAt _ p]
  exact (ve (posJ _ p) (posJ _ (posE _ _)) (lawL a b c p)).symm
theorem pick (a x) : ∃ y, ev (Q a) x = ev 1 (ev a (pair x y)) := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  refine ⟨v (W a c), ?_⟩
  rw [pv p (posE _ _),applyAt _ p,applyAt _ (posE _ _),applyAt _ (posJ _ (posE _ _))]
  exact ve (posJ _ p) (posJ _ (posJ _ (posE _ _))) (lawJ 0 a c p)
theorem rawCheck (a x y) : D (ev (Q a) x) hz (ev a (pair x y)) = v 0 := by
  obtain ⟨c,p,rfl⟩ := existsPos x
  obtain ⟨b,q,rfl⟩ := existsPos y
  rw [D,hz,atZero (by decide : 0<1),applyAt _ p,pv (posJ _ p) (posI _ (by decide : 0<1)),
    pv p q,applyAt _ (posE _ _),pv (posE _ _) (posJ _ (posE _ _)),applyAt _ (posE _ _)]
  exact mzero (posJ _ (posE _ _)) (lawM b a c p)
/- Apply the quantifier to the constant function with value x. -/
theorem erase (x : V) : D (ev 1 x) hz x = v 0 := by
  obtain ⟨a,_,e⟩ := constantMap x
  obtain ⟨y,s⟩ := pick a (v 0)
  have r := rawCheck a (v 0) y
  rwa [s,e] at r

/- Correct the raw gate by its value at zero. The corrected gate is
   represented using only composition, pairing and constant maps. -/
noncomputable section
def rep (g : V → V) := ∃ a : Nat, 0<a ∧ ∀ t, ev a t = g t
theorem rep.post {g} (e : rep g) (a) : rep (fun t => ev a (g t)) := by
  obtain ⟨b,p,k⟩ := e
  exact ⟨an a b,posJ _ p,fun t => by rw [comp a p,k]⟩
theorem rep.pairing {f g} (e : rep f) (h : rep g) : rep (fun t => pair (f t) (g t)) := by
  obtain ⟨a,p,k⟩ := e
  obtain ⟨b,_,d⟩ := h
  exact ⟨pn a b,posE _ _,fun t => by rw [fork p,k,d]⟩
theorem corrected : rep (fun t =>
    D (ev 1 (ev 0 (pair (ev L t) (v 0)))) hz (ev 0 t)) := by
  have l : rep (ev L) := ⟨L,posL,fun _ => rfl⟩
  have z : rep (fun _ => v 0) := constantMap _
  have d : rep (ev 0) := ⟨an 0 ident,posJ 0 posIdent,fun x => by rw [comp 0 posIdent,ident_ok]⟩
  exact ((((((l.pairing z).post 0).post 1).pairing (constantMap hz)).pairing d).post 0)
def delta : Nat := corrected.choose
theorem delta_eq (x y t) : ev delta (pair (pair x y) t) =
    D (ev 1 (D x y (v 0))) hz (D x y t) := by
  unfold delta
  rw [corrected.choose_spec.2]
  dsimp only
  rw [left]
  rfl

/-- A universal annihilator obtained by quantifying the diagonal projection. -/
def killer := ev (Q 0) (pair (v 0) (v 0))
theorem kill (t : V) : D killer hz t = v 0 := by
  have e := rawCheck 0 (pair (v 0) (v 0)) t
  change D killer hz (D (v 0) (v 0) t) = v 0 at e
  rwa [diagonal] at e

def mkData (marker : V) : Z2Fixed.Data V Nat where
  ev := ev
  pair := pair
  l := L
  r := an 0 ident
  d := delta
  z := v 0
  w := marker
  left := left
  right := fun x t => by rw [comp 0 posIdent,ident_ok]; exact diagonal _ _
  pos := fun i => 0<i
  posL := posL
  posR := posJ 0 posIdent
  constMap := constantMap
  compose f g p := ⟨an f g,posJ _ p,comp f p⟩
  fork f g p := ⟨pn f g,posE _ _,fork p g⟩
  pass := by
    intro x t
    rw [delta_eq,diagonal,diagonal,diagonal]
  coequal := by
    intro x y f
    rw [delta_eq,delta_eq,collapse x y f]
  null := fun x y => (delta_eq x y (v 0)).trans (erase _)

variable {marker : V}
theorem normalized {T} (h : (mkData marker).Cong T) (a x) :
    T (ev (Q a) x) hz ↔ ∀ y, T (ev a (pair x y)) (v 0) := by
  constructor
  · intro e y
    have k : T (D (ev (Q a) x) hz (ev a (pair x y))) (D hz hz (ev a (pair x y))) :=
      h.act 0 (h.pairing (h.pairing e (h.refl _)) (h.refl _))
    rw [rawCheck,diagonal] at k
    exact h.symm k
  · intro t
    obtain ⟨y,e⟩ := pick a x
    rw [e]
    exact h.act 1 (t y)

theorem trivial {T} (h : (mkData marker).Cong T) (a : T killer hz) (t : V) : T t (v 0) := by
  have k : T (D killer hz t) (D hz hz t) :=
    h.act 0 (h.pairing (h.pairing a (h.refl hz)) (h.refl t))
  rw [kill,diagonal] at k
  exact h.symm k
theorem different (n : ¬ Generated 2) : killer ≠ hz := by
  intro c
  have h := kill (v 1)
  rw [c,diagonal] at h
  apply separated n
  have e : Rel (name 0).val (name 1).val := Quotient.exact h.symm
  rw [name_eq (by decide : 0<1)] at e
  exact e
def enum (i : Nat) := (v (CountUp.unpair i).1,v (CountUp.unpair i).2)
theorem onto (x y : V) : ∃ i, enum i = (x,y) := by
  obtain ⟨c,_,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  exact ⟨CountUp.pair c b,by simp only [enum,CountUp.unpair_pair]⟩

theorem switch {T a b} (h : (mkData a).Cong T) : (mkData b).Cong T :=
  ⟨h.refl,h.symm,h.trans,h.pairing,h.act⟩

def Simple (w : V) (T : V → V → Prop) :=
  ∀ S, (mkData w).Cong S → Z2Fixed.Data.Sub T S → S w (v 0) → ∀ t, S t (v 0)

/-- Maximize while keeping the annihilator apart from the diagonal.
    In the resulting quotient at least one endpoint differs from zero.
    Any strict extension identifies both endpoints and collapses every value. -/
theorem maximalMarked (n : ¬ Generated 2) :
    ∃ w T, (mkData w).Cong T ∧ (mkData w).Separates T ∧
      (mkData w).Maximal T ∧ Simple w T := by
  obtain ⟨T,h,p,mx⟩ := (mkData killer).maximal_pair killer hz (different n) enum onto
  obtain ⟨w,pw⟩ : ∃ w, ¬ T w (v 0) := by
    by_cases e : T killer (v 0)
    · exact ⟨hz,fun g => p (h.trans e (h.symm g))⟩
    · exact ⟨killer,e⟩
  refine ⟨w,T,switch h,pw,?_,?_⟩
  · intro S cs ps ts
    apply mx S (switch cs) _ ts
    intro k
    exact ps (trivial cs k w)
  · intro S cs ts sw
    apply trivial cs
    apply Classical.byContradiction
    intro e
    exact pw (mx S (switch cs) e ts sw)
#print axioms maximalMarked
end
end Z155
