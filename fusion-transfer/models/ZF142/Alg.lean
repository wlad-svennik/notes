import Names
import Symbols
/- The point algebra of the seven rows, its maximal quotient, and the
   passage to the set-theoretic interface. The only facts used about the
   numerical rows are the fields of `Alg`. -/
namespace Seven

structure Alg (V : Type) where
  pt : Nat → V
  act : Nat → V → V
  cell : V → V → V
  ap : Nat → Nat → Nat
  code : Nat → Nat → Nat
  Q : Nat → Nat
  H : Nat → Nat
  key : Nat → Nat → Nat
  onto : ∀ x, ∃ n, 0 < n ∧ pt n = x
  appos : ∀ a b, 0 < b → 0 < ap a b
  codepos : ∀ a b, 0 < code a b
  Qpos : ∀ a, 0 < Q a
  Hpos : ∀ a, 0 < a → 0 < H a
  keypos : ∀ a b, 0 < a → 0 < b → 0 < key a b
  appPt : ∀ a b, 0 < b → pt (ap a b) = act a (pt b)
  comp : ∀ a b, 0 < b → ∀ y, act (ap a b) y = act a (act b y)
  codePt : ∀ a b, 0 < a → 0 < b → pt (code a b) = cell (pt a) (pt b)
  codeF : ∀ a b, 0 < a → 0 < b → ∀ y, act (code a b) y = cell (act a y) (act b y)
  pre : ∀ a, 0 < a → ∀ y, act (Q a) y = cell y (pt a)
  gate : ∀ x t, act 0 (cell (cell x t) x) = t
  compat : ∀ a x y, act 0 (cell (cell x (act a x)) y) = act 0 (cell (cell x (act a y)) y)
  norm : ∀ a, 0 < a → ∀ t, act a (act (H a) (act a t)) = act a t
  keyPt : (∀ (E : V → V → Prop), Equivalence E → (∀ f x y, E x y → E (act f x) (act f y)) →
            ∀ c b d, 0 < c → 0 < b → 0 < d → E (pt b) (pt d) → E (pt (key c b)) (pt (key c d))) ∨
          (∀ (E : V → V → Prop), Equivalence E → (∀ f x y, E x y → E (act f x) (act f y)) →
            ∀ c b d, 0 < c → 0 < b → 0 < d → E (pt c) (pt d) → E (pt (key c b)) (pt (key d b)))
  row : ∀ c b, 0 < c → 0 < b → ∀ y,
    let d := pt (Q c)
    let v := act 0 (cell (act 0 (cell d y)) (pt b))
    act 0 (cell (act 0 (cell d (pt (Q (key c b))))) v) = act 0 (cell (act c v) (act b v))

namespace Alg
noncomputable section
open Classical
variable {V : Type} (A : Alg V)
def rd (w y : V) := A.act 0 (A.cell w y)
def Named (f : V → V) := ∃ a, 0 < a ∧ ∀ t, A.act a t = f t
variable {A}
theorem Named.post {g} (e : A.Named g) (a) : A.Named (fun t => A.act a (g t)) := by
  obtain ⟨b,h,k⟩ := e
  exact ⟨A.ap a b,A.appos _ _ h,fun t => by rw [A.comp a b h,k]⟩
theorem Named.pairing {f g} (e : A.Named f) (h : A.Named g) :
    A.Named (fun t => A.cell (f t) (g t)) := by
  obtain ⟨a,ha,k⟩ := e
  obtain ⟨b,hb,d⟩ := h
  exact ⟨A.code a b,A.codepos _ _,fun t => by rw [A.codeF a b ha hb,k,d]⟩
theorem Named.read {f g} (e : A.Named f) (h : A.Named g) :
    A.Named (fun t => A.rd (f t) (g t)) := (e.pairing h).post 0
theorem idName : ∃ i, 0 < i ∧ ∀ t, A.act i t = t := by
  let f := A.ap 0 (A.Q 1)
  have hf : 0 < f := A.appos _ _ (A.Qpos _)
  have ef (w) : A.act f w = A.rd w (A.pt 1) := by
    simp only [f,rd]; rw [A.comp _ _ (A.Qpos _),A.pre _ (by decide)]
  refine ⟨A.ap f (A.H f),A.appos _ _ (A.Hpos _ hf),fun t => ?_⟩
  have h := A.norm f hf (A.cell (A.pt 1) t)
  have e : A.act f (A.cell (A.pt 1) t) = t := (ef _).trans (A.gate _ _)
  rw [e] at h
  rw [A.comp _ _ (A.Hpos _ hf)]
  exact h
theorem Named.id : A.Named (fun t => t) := idName
theorem Named.con (x : V) : A.Named (fun _ => x) := by
  obtain ⟨n,hn,rfl⟩ := A.onto x
  have pre : A.Named (fun y => A.cell y (A.pt n)) := ⟨A.Q n,A.Qpos _,A.pre n hn⟩
  obtain ⟨a,ha,e⟩ := pre.read Named.id
  exact ⟨a,ha,fun t => (e t).trans (A.gate _ _)⟩
theorem Named.bind {f g} (a : A.Named f) (b : A.Named g) : A.Named (fun x => f (g x)) := by
  obtain ⟨i,_,hi⟩ := a
  rw [← funext hi]
  exact b.post i
theorem Named.at (a : Nat) : A.Named (A.act a) := Named.id.post a

variable (A)
def Sub (R S : V → V → Prop) : Prop := ∀ ⦃x y⦄, R x y → S x y
structure Cong (R : V → V → Prop) : Prop where
  refl : ∀ x, R x x
  symm : ∀ ⦃x y⦄, R x y → R y x
  trans : ∀ ⦃x y z⦄, R x y → R y z → R x z
  act : ∀ f, ∀ ⦃x y⦄, R x y → R (A.act f x) (A.act f y)
variable {A}
theorem Cong.maps {E} (h : A.Cong E) {f} (a : A.Named f) {x y} (e : E x y) : E (f x) (f y) := by
  obtain ⟨i,_,k⟩ := a
  rw [← k,← k]
  exact h.act _ e
theorem Cong.cell {E} (h : A.Cong E) {a b c d} (e : E a b) (f : E c d) :
    E (A.cell a c) (A.cell b d) :=
  h.trans (h.maps (Named.id.pairing (Named.con c)) e) (h.maps ((Named.con b).pairing Named.id) f)

theorem maximal_pair (x₀ y₀ : V) (nontrivial : x₀ ≠ y₀)
    (enum : Nat → V × V) (onto : ∀ a b, ∃ i, enum i = (a,b)) :
    ∃ R, A.Cong R ∧ ¬ R x₀ y₀ ∧ ∀ S, A.Cong S → ¬ S x₀ y₀ → Sub R S → Sub S R := by
  classical
  let Stage := { R : V → V → Prop // A.Cong R ∧ ¬ R x₀ y₀ }
  have init : A.Cong Eq := by
    constructor
    · exact fun _ => rfl
    · exact fun _ _ e => e.symm
    · exact fun _ _ _ a b => a.trans b
    · exact fun f _ _ e => congrArg (A.act f) e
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
  have ct : A.Cong T := by
    constructor
    · exact fun x => sub 0 ((chain 0).property.1.refl x)
    · rintro a b ⟨n,e⟩
      exact sub n ((chain n).property.1.symm e)
    · rintro a b c ⟨n,e⟩ ⟨k,f⟩
      exact sub (max n k) ((chain _).property.1.trans (mono n _ (Nat.le_max_left n k) e)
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

theorem indistinguishable {E} (h : A.Cong E) (p q : V)
    (maxi : ∀ S, A.Cong S → ¬ S p q → Sub E S → Sub S E)
    (x y) (ne : ¬ E x y) (f) (mf : A.Named f) :
    E (A.rd (A.cell x (f p)) y) (A.rd (A.cell x (f q)) y) := by
  let S := fun a b => ∀ g, A.Named g → E (A.rd (A.cell x (g a)) y) (A.rd (A.cell x (g b)) y)
  have c : A.Cong S := by
    constructor
    · exact fun _ _ _ => h.refl _
    · exact fun _ _ e g mg => h.symm (e g mg)
    · exact fun _ _ _ e d g mg => h.trans (e g mg) (d g mg)
    · exact fun i a b e g mg => e _ (mg.bind (Named.at i))
  have sub : Sub E S := fun _ _ e g mg =>
    h.act 0 (h.cell (h.cell (h.refl _) (h.maps mg e)) (h.refl _))
  have t : S x y := by
    rintro g ⟨i,_,k⟩
    rw [← k,← k]
    unfold rd
    rw [A.compat i x y]
    exact h.refl _
  have eq : S p q := Classical.byContradiction fun n => ne (maxi S c n sub t)
  exact eq f mf

variable (A)
structure Sep where
  E : V → V → Prop
  h : A.Cong E
  distinct : ¬ E (A.pt 0) (A.pt 1)
  maxi : ∀ S, A.Cong S → ¬ S (A.pt 0) (A.pt 1) → Sub E S → Sub S E
def enum (i : Nat) := (A.pt (CountUp.unpair i).1,A.pt (CountUp.unpair i).2)
theorem ontoPairs (x y : V) : ∃ i, A.enum i = (x,y) := by
  obtain ⟨c,_,rfl⟩ := A.onto x
  obtain ⟨b,_,rfl⟩ := A.onto y
  exact ⟨CountUp.pair c b,by simp only [enum,CountUp.unpair_pair]⟩
def separator (ne : A.pt 0 ≠ A.pt 1) : A.Sep :=
  let e := A.maximal_pair _ _ ne A.enum A.ontoPairs
  ⟨e.choose,e.choose_spec.1,e.choose_spec.2.1,e.choose_spec.2.2⟩

namespace Sep
variable {A} (s : A.Sep)
def st : Setoid V := ⟨s.E,s.h.refl,fun {_ _} e => s.h.symm e,fun {_ _ _} e g => s.h.trans e g⟩
abbrev P := Quotient s.st
def π := Quotient.mk s.st
def lift (i : Nat) : s.P → s.P := Quotient.lift (fun x => s.π (A.act i x))
  (fun _ _ e => Quotient.sound (s:=s.st) (s.h.act i e))
def cell : s.P → s.P → s.P := Quotient.lift₂ (fun x y => s.π (A.cell x y))
  (fun _ _ _ _ e h => Quotient.sound (s:=s.st) (s.h.cell e h))
def read (a b : s.P) := s.lift 0 (s.cell a b)
def Map (f : s.P → s.P) := ∃ i, 0<i ∧ s.lift i = f
theorem ok (f : s.P → s.P) (g) (m : A.Named g) (e : ∀ x, f (s.π x) = s.π (g x)) : s.Map f := by
  obtain ⟨i,p,w⟩ := m
  refine ⟨i,p,?_⟩
  funext x
  induction x using Quotient.ind with
  | _ x => exact (congrArg s.π (w x)).trans (e x).symm
theorem mapComp {f g} (u : s.Map f) (w : s.Map g) : s.Map (fun x => f (g x)) := by
  obtain ⟨i,_,rfl⟩ := u
  obtain ⟨j,_,rfl⟩ := w
  exact s.ok _ _ ((Named.id.post j).post i) (fun _ => rfl)
theorem mapCode {f g} (u : s.Map f) (w : s.Map g) : s.Map (fun x => s.cell (f x) (g x)) := by
  obtain ⟨i,_,rfl⟩ := u
  obtain ⟨j,_,rfl⟩ := w
  exact s.ok _ _ ((Named.id.post i).pairing (Named.id.post j)) (fun _ => rfl)
theorem mapRead {f g} (u : s.Map f) (w : s.Map g) : s.Map (fun x => s.read (f x) (g x)) :=
  s.mapComp (s.ok (s.lift 0) _ (Named.at 0) (fun _ => rfl)) (s.mapCode u w)

@[instance_reducible] def core : Core s.P where
  p := s.π (A.pt 0)
  q := s.π (A.pt 1)
  sep := fun e => s.distinct (Quotient.exact e)
  cell := s.cell
  rd := s.read
  diag := by
    intro x y; induction x using Quotient.ind with
    | _ a => induction y using Quotient.ind with
      | _ b => exact congrArg s.π (A.gate a b)
  Map := s.Map
  off0 := by
    intro x y; induction x using Quotient.ind with
    | _ a => induction y using Quotient.ind with
      | _ b =>
        rintro n _ ⟨i,_,rfl⟩
        exact Quotient.sound (s:=s.st) (indistinguishable s.h _ _ s.maxi a b (fun e =>
          n (Quotient.sound (s:=s.st) e)) _ (Named.at i))
  input := s.ok _ _ Named.id (fun _ => rfl)
  const := by
    intro x; induction x using Quotient.ind with
    | _ a => exact s.ok _ _ (Named.con a) (fun _ => rfl)
  comp := s.mapComp
  code := s.mapCode
  read := s.mapRead
  inverse := by
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨s.lift (A.H i),⟨_,A.Hpos _ hi,rfl⟩,?_⟩
    intro x
    induction x using Quotient.ind with
    | _ t => exact congrArg s.π (A.norm i hi t)

def names : @Names s.P s.core :=
  letI := s.core
  { pt := fun n => s.π (A.pt n)
    F := s.lift
    ap := A.ap
    code := A.code
    Q := A.Q
    key := A.key
    onto := by
      intro x; induction x using Quotient.ind with
      | _ a =>
        obtain ⟨n,h,rfl⟩ := A.onto a
        exact ⟨n,h,rfl⟩
    maps := fun m => m
    named := fun a h => ⟨a,h,rfl⟩
    appos := A.appos
    codepos := A.codepos
    Qpos := A.Qpos
    keypos := A.keypos
    appPt := fun a b h => congrArg s.π (A.appPt a b h)
    appF := by
      intro a b h x; induction x using Quotient.ind with
      | _ t => exact congrArg s.π (A.comp a b h t)
    codePt := fun a b h k => congrArg s.π (A.codePt a b h k)
    codeF := by
      intro a b h k x; induction x using Quotient.ind with
      | _ t => exact congrArg s.π (A.codeF a b h k t)
    pre := by
      intro a h x; induction x using Quotient.ind with
      | _ t => exact congrArg s.π (A.pre a h t)
    keyPt := by
      have eq := s.st.iseqv
      refine A.keyPt.imp ?_ ?_ <;> intro h c b d hc hb hd e <;>
        exact Quotient.sound (s:=s.st) (h s.E eq (fun f _ _ e => s.h.act f e) c b d hc hb hd (Quotient.exact e))
    row := by
      intro c b hc hb x; induction x using Quotient.ind with
      | _ t => exact congrArg s.π (A.row c b hc hb t) }
end Sep
end
end Alg
end Seven
