import World
namespace ImagePoints
open Gate42 RawImage
noncomputable section
def rep (g : V → V) := ∃ a : Nat, 0<a ∧ ∀ t, ev a t = g t
theorem rep.post {g} (e : rep g) (a) : rep (fun t => ev a (g t)) := by
  obtain ⟨b,p,k⟩ := e
  exact ⟨an a b,posJ _ p,fun t => by rw [comp a p,k]⟩
theorem rep.pairing {f g} (e : rep f) (h : rep g) : rep (fun t => pair (f t) (g t)) := by
  obtain ⟨a,p,k⟩ := e
  obtain ⟨b,_,d⟩ := h
  exact ⟨pn a b,posE _ _,fun t => by rw [fork p,k,d]⟩

theorem rep.right {f} (h : rep f) :
    rep (fun t => T (f t) (ev L (f t))) :=
  (h.pairing (h.post L)).post 0

theorem identityRep : rep id := by
  obtain ⟨c,p,r⟩ := constantMap (v 1)
  have a : rep (fun x => pair (v 1) x) := ⟨K 1,posE _ _,prefixMap posL⟩
  have b : rep (fun _ => v 1) := ⟨c,p,r⟩
  obtain ⟨f,q,e⟩ := (a.pairing b).post 0
  exact ⟨f,q,fun t => (e t).trans (diagonal (v 1) t)⟩

def Rname := identityRep.right.choose
theorem posR : 0 < Rname := identityRep.right.choose_spec.1
theorem right (x y : V) : ev Rname (pair x y) = y := by
  rw [Rname,identityRep.right.choose_spec.2]
  dsimp only [id]
  rw [left]
  exact diagonal _ _
theorem rep.bind {f g} (a : rep f) (b : rep g) : rep (fun x => f (g x)) := by
  obtain ⟨i,p,hi⟩ := a
  simp only [← funext hi]
  exact b.post i
theorem rep.con (x : V) : rep (fun _ => x) := constantMap x

def Sub (R S : V → V → Prop) : Prop := ∀ ⦃x y⦄, R x y → S x y
structure Cong (R : V → V → Prop) : Prop where
  refl : ∀ x, R x x
  symm : ∀ ⦃x y⦄, R x y → R y x
  trans : ∀ ⦃x y z⦄, R x y → R y z → R x z
  pairing : ∀ {a b c d}, R a b → R c d → R (pair a c) (pair b d)
  act : ∀ f, ∀ ⦃x y⦄, R x y → R (ev f x) (ev f y)
theorem maximal_pair (x₀ y₀ : V) (nontrivial : x₀ ≠ y₀)
    (enum : Nat → V × V) (onto : ∀ a b, ∃ i, enum i = (a,b)) :
    ∃ R, Cong R ∧ ¬ R x₀ y₀ ∧ ∀ S, Cong S → ¬ S x₀ y₀ → Sub R S → Sub S R := by
  classical
  let Stage := { R : V → V → Prop // Cong R ∧ ¬ R x₀ y₀ }
  have init : Cong Eq := by
    constructor
    · exact fun _ => rfl
    · exact fun _ _ e => e.symm
    · exact fun _ _ _ a b => a.trans b
    · rintro _ _ _ _ rfl rfl; rfl
    · exact fun f _ _ e => congrArg (ev f) e
  have prop : ¬ (@Eq V) x₀ y₀ := nontrivial
  let Good (n : Nat) (r s : Stage) := Sub r.val s.val ∧ s.val (enum n).1 (enum n).2
  let next (n : Nat) (r : Stage) : Stage :=
    if ex : ∃ s, Good n r s then ex.choose else r
  let chain : Nat → Stage := Nat.rec ⟨Eq,init,prop⟩ next
  have inc (n) : Sub (chain n).val (chain (n+1)).val := by
    change Sub _ (next n (chain n)).val
    unfold next
    split
    · next ex => exact ex.choose_spec.1
    · exact fun _ _ h => h
  have mono (i j) (e : i ≤ j) : Sub (chain i).val (chain j).val := by
    induction e with
    | refl => exact fun _ _ h => h
    | step _ ih => exact fun _ _ h => inc _ (ih h)
  let T : V → V → Prop := fun x y => ∃ n, (chain n).val x y
  have sub (n) : Sub (chain n).val T := fun _ _ h => ⟨n,h⟩
  have ct : Cong T := by
    constructor
    · exact fun x => sub 0 ((chain 0).property.1.refl x)
    · rintro a b ⟨n,e⟩
      exact sub n ((chain n).property.1.symm e)
    · rintro a b c ⟨n,e⟩ ⟨k,f⟩
      exact sub (max n k) ((chain _).property.1.trans (mono n _ (Nat.le_max_left n k) e)
        (mono k _ (Nat.le_max_right n k) f))
    · rintro a b c d ⟨n,e⟩ ⟨k,f⟩
      exact sub (max n k) ((chain _).property.1.pairing (mono n _ (Nat.le_max_left n k) e)
        (mono k _ (Nat.le_max_right n k) f))
    · rintro f a b ⟨n,e⟩
      exact sub n ((chain n).property.1.act f e)
  have pt : ¬ T x₀ y₀ := by
    rintro ⟨n,e⟩
    exact (chain n).property.2 e
  refine ⟨T,ct,pt,?_⟩
  intro S cs ps ts a b ab
  obtain ⟨n,en⟩ := onto a b
  have ex : ∃ s, Good n (chain n) s := by
    refine ⟨⟨S,cs,ps⟩,fun _ _ e => ts (sub n e),?_⟩
    rw [en]
    exact ab
  apply sub (n+1)
  change (next n (chain n)).val a b
  have h := ex.choose_spec.2
  rw [en] at h
  simpa only [next, dite_eq_left ex] using h

def enum (i : Nat) := (v (CountUp.unpair i).1,v (CountUp.unpair i).2)
theorem onto (x y : V) : ∃ i, enum i = (x,y) := by
  obtain ⟨c,_,rfl⟩ := existsPos x
  obtain ⟨b,_,rfl⟩ := existsPos y
  exact ⟨CountUp.pair c b,by simp only [enum,CountUp.unpair_pair]⟩

variable {E : V → V → Prop}
theorem Cong.maps (h : Cong E) {f} (a : rep f) {x y} (e : E x y) : E (f x) (f y) := by
  obtain ⟨i,_,k⟩ := a
  rw [← k,← k]
  exact h.act _ e
theorem off (h : Cong E)
    (maxi : ∀ S, Cong S → ¬ S (v 0) (v 1) → Sub E S → Sub S E)
    (x y) (ne : ¬ E x y) (f) (mf : rep f) :
    E (D x y (f (v 0))) (D x y (f (v 1))) := by
  let S := fun a b => ∀ g, rep g → E (D x y (g a)) (D x y (g b))
  have c : Cong S := by
    constructor
    · exact fun _ _ _ => h.refl _
    · exact fun _ _ e g mg => h.symm (e g mg)
    · exact fun _ _ _ e d g mg => h.trans (e g mg) (d g mg)
    · intro a b u w e d g mg
      exact h.trans (e _ (mg.bind (identityRep.pairing (rep.con u))))
         (d _ (mg.bind ((rep.con b).pairing identityRep)))
    · intro i a b e g mg
      exact e _ (mg.bind (identityRep.post i))
  have sub : Sub E S := fun _ _ e g mg =>
    h.act 0 (h.pairing (h.pairing (h.refl _) (h.maps mg e)) (h.refl _))
  have t : S x y := by
    rintro g ⟨i,_,k⟩
    rw [← k,← k,collapse]
    exact h.refl _
  have eq : S (v 0) (v 1) := Classical.byContradiction fun n => ne (maxi S c n sub t)
  exact eq f mf

structure Sep where
  E : V → V → Prop
  h : Cong E
  distinct : ¬ E (v 0) (v 1)
  maxi : ∀ S, Cong S → ¬ S (v 0) (v 1) → Sub E S → Sub S E

def separator (ng : ¬ Generated 2) : Sep :=
  let e := maximal_pair _ _ (nontrivial ng) enum onto
  ⟨e.choose,e.choose_spec.1,e.choose_spec.2.1,e.choose_spec.2.2⟩
namespace Sep
variable (s : Sep)
def st : Setoid V := ⟨s.E,s.h.refl,fun {_ _} e => s.h.symm e,fun {_ _ _} e g => s.h.trans e g⟩
abbrev P := Quotient s.st
def π := Quotient.mk s.st
def lift (i : Nat) : s.P → s.P := Quotient.lift (fun x => s.π (ev i x))
  (fun _ _ e => Quotient.sound (s:=s.st) (s.h.act i e))
def pr : s.P → s.P → s.P := Quotient.lift₂ (fun x y => s.π (pair x y))
  (fun _ _ _ _ e h => Quotient.sound (s:=s.st) (s.h.pairing e h))
def read (a b : s.P) := s.lift 0 (s.pr a b)
def Map (f : s.P → s.P) := ∃ i, 0<i ∧ s.lift i = f
theorem point (i x) : s.lift i (s.π x) = s.π (ev i x) := rfl
theorem ok (f : s.P → s.P) (g) (m : rep g) (e : ∀ x, f (s.π x) = s.π (g x)) : s.Map f := by
  obtain ⟨i,p,w⟩ := m
  refine ⟨i,p,funext ?_⟩
  intro x
  induction x using Quotient.ind with
  | _ x => exact (congrArg s.π (w x)).trans (e x).symm
theorem mapLift (i) : s.Map (s.lift i) := s.ok _ _ (identityRep.post i) (fun _ => rfl)
theorem mapComp {f g} (u : s.Map f) (w : s.Map g) : s.Map (fun x => f (g x)) := by
  obtain ⟨i,_,rfl⟩ := u
  obtain ⟨j,_,rfl⟩ := w
  exact s.ok _ _ ((identityRep.post j).post i) (fun _ => rfl)
theorem mapPair {f g} (u : s.Map f) (w : s.Map g) : s.Map (fun x => s.pr (f x) (g x)) := by
  obtain ⟨i,_,rfl⟩ := u
  obtain ⟨j,_,rfl⟩ := w
  exact s.ok _ _ ((identityRep.post i).pairing (identityRep.post j)) (fun _ => rfl)
@[instance_reducible] def world : Internal.World s.P where
  p := s.π (v 0)
  q := s.π (v 1)
  sep := fun e => s.distinct (Quotient.exact e)
  pair := s.pr
  l := s.lift L
  r := s.lift Rname
  left := by
    intro x y; induction x using Quotient.ind with
    | _ a => induction y using Quotient.ind with
      | _ b => exact congrArg s.π (left a b)
  right := by
    intro x y; induction x using Quotient.ind with
    | _ a => induction y using Quotient.ind with
      | _ b => exact congrArg s.π (right a b)
  rd := s.read
  diag := by
    intro x y; induction x using Quotient.ind with
    | _ a => induction y using Quotient.ind with
      | _ b => exact congrArg s.π (diagonal a b)
  diff := by
    intro x y; induction x using Quotient.ind with
    | _ a => induction y using Quotient.ind with
      | _ b =>
        intro n
        exact Quotient.sound (s:=s.st) (off s.h s.maxi a b (fun e =>
          n (Quotient.sound (s:=s.st) e)) id identityRep)
  idem := by
    have f : rep (fun x => D x (v 1) (v 0)) :=
      ((identityRep.pairing (rep.con _)).pairing (rep.con _)).post 0
    have u := off s.h s.maxi _ _ s.distinct _ f
    rw [diagonal] at u
    exact Quotient.sound (s:=s.st) u
  Map := s.Map
  input := s.ok _ _ identityRep (fun _ => rfl)
  const := by
    intro x; induction x using Quotient.ind with
    | _ a => exact s.ok _ _ (rep.con a) (fun _ => rfl)
  comp := s.mapComp
  projL := s.mapLift _
  projR := s.mapLift _
  join := s.mapPair
  read := fun a b => s.mapComp (s.mapLift _) (s.mapPair a b)
  collapse := by
    rintro f ⟨i,_,rfl⟩
    exact congrArg s.π (ImagePoints.collapse (v 0) (v 1) i)
  inverse := by
    rintro f ⟨i,p,rfl⟩
    refine ⟨s.lift (H i),s.mapLift _,?_⟩
    intro t;induction t using Quotient.ind with
    | _ t => exact congrArg s.π (inverse p t)
  store := by
    rintro f ⟨i,p,rfl⟩
    refine ⟨s.π (v (Q i)),s.π (v (Q (H i))),?_⟩
    rintro g ⟨j,_,rfl⟩
    refine ⟨s.π (v (Q j)),?_⟩
    intro t;induction t using Quotient.ind with
    | _ t => exact congrArg s.π (fusion p j t)
#print axioms world
end Sep
end
end ImagePoints
