import Axes
import Tests

/- Countable maximal congruences, adapted from the ZF150 proof.
   No storage law enters this construction. Unary operations are indexed
   by raw names. Equality of their points need not give equal actions. -/
namespace FusionModel
open Points Axis
noncomputable section
theorem ordered {A : Type} (f : A → A → A) {R : A → A → Prop}
    (m : ∀ {x y z t}, R x y → R z t → R (f x z) (f y t)) {x y z t}
    (a : R x y) (b : R z t) : R (args f x z) (args f y t) := by
  first | exact m a b | exact m b a
theorem mapArgs {A : Type} (f : A → A → A) {M : (A → A) → Prop}
    (m : ∀ {u v}, M u → M v → M (fun t => f (u t) (v t))) {u v}
    (a : M u) (b : M v) : M (fun t => args f (u t) (v t)) := by
  first | exact m a b | exact m b a

abbrev V := Point
def Named (f : V → V) := ∃ a : Nat, 0<a ∧ ∀ t, act a t = f t
theorem Named.post {g} (e : Named g) (a) : Named (fun t => act a (g t)) := by
  obtain ⟨b,h,k⟩ := e
  exact ⟨ap a b,argPos _ h,fun t => by rw [compAction a h,k]⟩
theorem Named.pairing {f g} (e : Named f) (h : Named g) :
    Named (fun t => duo (f t) (g t)) := by
  obtain ⟨a,ha,k⟩ := e
  obtain ⟨b,hb,d⟩ := h
  exact ⟨forkName a b,forkPos _ _,fun t => by rw [forkLaw ha hb,k,d]⟩
theorem identityRep : Named id := ⟨ident,identPos,identAction⟩
def Rname := Axis.second.choose
theorem snd (x y : V) : act Rname (duo x y) = y := Axis.second.choose_spec.2 x y
theorem Named.bind {f g} (a : Named f) (b : Named g) : Named (fun x => f (g x)) := by
  obtain ⟨i,_,hi⟩ := a
  rw [← funext hi]
  exact b.post i
theorem Named.con (x : V) : Named (fun _ => x) := constantName x

def Sub (R S : V → V → Prop) : Prop := ∀ ⦃x y⦄, R x y → S x y
structure Cong (R : V → V → Prop) : Prop where
  refl : ∀ x, R x x
  symm : ∀ ⦃x y⦄, R x y → R y x
  trans : ∀ ⦃x y z⦄, R x y → R y z → R x z
  pairing : ∀ {a b c d}, R a b → R c d → R (duo a c) (duo b d)
  act : ∀ f, ∀ ⦃x y⦄, R x y → R (act f x) (act f y)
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
    · exact fun f _ _ e => congrArg (act f) e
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

def enum (i : Nat) := (pt (CountUp.unpair i).1,pt (CountUp.unpair i).2)
theorem onto (x y : V) : ∃ i, enum i = (x,y) := by
  obtain ⟨c,_,rfl⟩ := hasRep x
  obtain ⟨b,_,rfl⟩ := hasRep y
  exact ⟨CountUp.pair c b,by simp only [enum,CountUp.unpair_pair]⟩

variable {E : V → V → Prop}
theorem Cong.maps (h : Cong E) {f} (a : Named f) {x y} (e : E x y) : E (f x) (f y) := by
  obtain ⟨i,_,k⟩ := a
  rw [← k,← k]
  exact h.act _ e
theorem indistinguishable (h : Cong E)
    (maxi : ∀ S, Cong S → ¬ S (pt 0) (pt 1) → Sub E S → Sub S E)
    (x y) (ne : ¬ E x y) (f) (mf : Named f) :
    E (gateD x y (f (pt 0))) (gateD x y (f (pt 1))) := by
  let S := fun a b => ∀ g, Named g → E (gateD x y (g a)) (gateD x y (g b))
  have c : Cong S := by
    constructor
    · exact fun _ _ _ => h.refl _
    · exact fun _ _ e g mg => h.symm (e g mg)
    · exact fun _ _ _ e d g mg => h.trans (e g mg) (d g mg)
    · intro a b u w e d g mg
      exact h.trans (e _ (mg.bind (identityRep.pairing (Named.con u))))
         (d _ (mg.bind ((Named.con b).pairing identityRep)))
    · intro i a b e g mg
      exact e _ (mg.bind (identityRep.post i))
  have sub : Sub E S := fun _ _ e g mg =>
    h.act 0 (ordered duo h.pairing (h.pairing (h.refl _) (h.maps mg e)) (h.refl _))
  have t : S x y := by
    rintro g ⟨i,_,k⟩
    rw [← k,← k,compatibility i x y]
    exact h.refl _
  have eq : S (pt 0) (pt 1) := Classical.byContradiction fun n => ne (maxi S c n sub t)
  exact eq f mf

structure Sep where
  E : V → V → Prop
  h : Cong E
  distinct : ¬ E (pt 0) (pt 1)
  maxi : ∀ S, Cong S → ¬ S (pt 0) (pt 1) → Sub E S → Sub S E

def separator (ne : pt 0 ≠ pt 1) : Sep :=
  let e := maximal_pair _ _ ne enum onto
  ⟨e.choose,e.choose_spec.1,e.choose_spec.2.1,e.choose_spec.2.2⟩
namespace Sep
variable (s : Sep)
def st : Setoid V := ⟨s.E,s.h.refl,fun {_ _} e => s.h.symm e,fun {_ _ _} e g => s.h.trans e g⟩
abbrev P := Quotient s.st
def π := Quotient.mk s.st
def lift (i : Nat) : s.P → s.P := Quotient.lift (fun x => s.π (act i x))
  (fun _ _ e => Quotient.sound (s:=s.st) (s.h.act i e))
def pr : s.P → s.P → s.P := Quotient.lift₂ (fun x y => s.π (duo x y))
  (fun _ _ _ _ e h => Quotient.sound (s:=s.st) (s.h.pairing e h))
def read (a b : s.P) := s.lift 0 (args s.pr a b)
def Map (f : s.P → s.P) := ∃ i, 0<i ∧ ∀ t, s.lift i t = f t
theorem point (i x) : s.lift i (s.π x) = s.π (act i x) := rfl
theorem ok (f : s.P → s.P) (g) (m : Named g) (e : ∀ x, f (s.π x) = s.π (g x)) : s.Map f := by
  obtain ⟨i,p,w⟩ := m
  refine ⟨i,p,?_⟩
  intro x
  induction x using Quotient.ind with
  | _ x => exact (congrArg s.π (w x)).trans (e x).symm
theorem mapLift (i) : s.Map (s.lift i) := s.ok _ _ (identityRep.post i) (fun _ => rfl)
theorem mapComp {f g} (u : s.Map f) (w : s.Map g) : s.Map (fun x => f (g x)) := by
  obtain ⟨i,_,e⟩ := u
  rw [← funext e]
  obtain ⟨j,_,d⟩ := w
  rw [← funext d]
  exact s.ok _ _ ((identityRep.post j).post i) (fun _ => rfl)
theorem mapPair {f g} (u : s.Map f) (w : s.Map g) : s.Map (fun x => s.pr (f x) (g x)) := by
  obtain ⟨i,_,e⟩ := u
  rw [← funext e]
  obtain ⟨j,_,d⟩ := w
  rw [← funext d]
  exact s.ok _ _ ((identityRep.post i).pairing (identityRep.post j)) (fun _ => rfl)
@[instance_reducible] def world : Internal.World s.P where
  p := s.π (pt 0)
  q := s.π (pt 1)
  sep := fun e => s.distinct (Quotient.exact e)
  pair := s.pr
  l := s.lift (H ident)
  r := s.lift Rname
  left := by
    intro x y; induction x using Quotient.ind with
    | _ a => induction y using Quotient.ind with
      | _ b => exact congrArg s.π (Axis.first a b)
  right := by
    intro x y; induction x using Quotient.ind with
    | _ a => induction y using Quotient.ind with
      | _ b => exact congrArg s.π (snd a b)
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
        exact Quotient.sound (s:=s.st) (indistinguishable s.h s.maxi a b (fun e =>
          n (Quotient.sound (s:=s.st) e)) id identityRep)
  idem := by
    have f : Named (fun x => gateD x (pt 1) (pt 0)) :=
      (mapArgs duo Named.pairing (identityRep.pairing (Named.con _)) (Named.con _)).post 0
    have u := indistinguishable s.h s.maxi _ _ s.distinct _ f
    rw [diagonal] at u
    exact Quotient.sound (s:=s.st) u
  Map := s.Map
  input := s.ok _ _ identityRep (fun _ => rfl)
  const := by
    intro x; induction x using Quotient.ind with
    | _ a => exact s.ok _ _ (Named.con a) (fun _ => rfl)
  comp := s.mapComp
  projL := s.mapLift _
  projR := s.mapLift _
  join := s.mapPair
  read := fun a b => s.mapComp (s.mapLift _) (mapArgs s.pr s.mapPair a b)
  collapse := by
    rintro f ⟨i,_,e⟩
    rw [← funext e]
    exact congrArg s.π (Points.compatibility i (pt 0) (pt 1))
  inverse := by
    rintro f ⟨i,_,e⟩
    rw [← funext e]
    obtain ⟨j,_,inv⟩ := inverseOnRange i
    refine ⟨s.lift j,s.mapLift _,?_⟩
    intro x
    induction x using Quotient.ind with
    | _ t => exact congrArg s.π (inv t)

theorem onto (x : s.P) : ∃ u, s.π u = x := Quotient.exists_rep x
theorem separated : s.π (pt 0) ≠ s.π (pt 1) := s.world.sep

/-- Pull a congruence back to the first quotient. Maximality forces it
    to identify the distinguished points. A represented case split then
    identifies any two points. -/
theorem simple (R : s.P → s.P → Prop) (eq : Equivalence R)
    (unary : ∀ a x y, R x y → R (s.lift a x) (s.lift a y))
    (binary : ∀ x y z w, R x y → R z w → R (s.pr x z) (s.pr y w))
    (x y : s.P) (ne : x ≠ y) (xy : R x y) (u v : s.P) : R u v := by
  classical
  letI : Internal.World s.P := s.world
  let S := fun a b => R (s.π a) (s.π b)
  have c : Cong S :=
    ⟨fun _ => eq.refl _, fun _ _ e => eq.symm e, fun _ _ _ e h => eq.trans e h,
      fun e h => binary _ _ _ _ e h, fun i _ _ e => unary i _ _ e⟩
  have sub : Sub s.E S := by
    intro a b e
    unfold S
    rw [show s.π a = s.π b from Quotient.sound (s:=s.st) e]
    exact eq.refl _
  have pq : S (pt 0) (pt 1) := by
    obtain ⟨a,rfl⟩ := s.onto x
    obtain ⟨b,rfl⟩ := s.onto y
    exact Classical.byContradiction fun bad =>
      ne (Quotient.sound (s:=s.st) (s.maxi S c bad sub xy))
  have m :=
    Internal.mif (Internal.teq Internal.World.input (Internal.World.const (s.π (pt 0))))
      (Internal.World.const u) (Internal.World.const v)
  change s.Map _ at m
  obtain ⟨i,_,h⟩ := m
  have z := unary i _ _ pq
  simp only [h,ite_true,ite_eq_right (Ne.symm s.separated)] at z
  exact z
#print axioms world
#print axioms simple
end Sep
end
end FusionModel
