import Std

/-!
A countable maximal-congruence argument for the zero tests.

V is the carrier after the initial equivalence on term codes. F indexes
represented maps. The map of a code is not presumed to factor through its
value. The marker w is assumed distinct from z and kept separate at every step.

No choice of a definable Skolem function is required for the quantifier.
-/
namespace Z2Fixed

structure Data (V F : Type) where
  ev : F → V → V
  pair : V → V → V
  l : F
  r : F
  d : F
  z : V
  w : V
  left : ∀ x y, ev l (pair x y) = x
  right : ∀ x y, ev r (pair x y) = y
  pos : F → Prop
  posL : pos l
  posR : pos r
  constMap : ∀ x, ∃ f, pos f ∧ ∀ t, ev f t = x
  compose : ∀ f g, pos g → ∃ k, pos k ∧ ∀ t, ev k t = ev f (ev g t)
  fork : ∀ f g, pos f → ∃ k, pos k ∧ ∀ t, ev k t = pair (ev f t) (ev g t)
  pass : ∀ x t, ev d (pair (pair x x) t) = t
  coequal : ∀ x y f, ev d (pair (pair x y) (ev f x)) = ev d (pair (pair x y) (ev f y))
  null : ∀ x y, ev d (pair (pair x y) z) = z

namespace Data
variable {V F : Type} (m : Data V F)
abbrev Rel (V : Type) := V → V → Prop
def gate (x y t : V) := m.ev m.d (m.pair (m.pair x y) t)
def Sub (R S : Rel V) : Prop := ∀ ⦃x y⦄, R x y → S x y
def Separates (R : Rel V) : Prop := ¬ R m.w m.z
structure Cong (R : Rel V) : Prop where
  refl : ∀ x, R x x
  symm : ∀ ⦃x y⦄, R x y → R y x
  trans : ∀ ⦃x y z⦄, R x y → R y z → R x z
  pairing : ∀ {a b c d}, R a b → R c d → R (m.pair a c) (m.pair b d)
  act : ∀ f, ∀ ⦃x y⦄, R x y → R (m.ev f x) (m.ev f y)
def Maximal (R : Rel V) := ∀ S, m.Cong S → m.Separates S → Sub R S → Sub S R

variable {m} {R : Rel V}

theorem maximal_exists (m : Data V F) (nontrivial : m.w ≠ m.z)
    (enum : Nat → V × V) (onto : ∀ a b, ∃ i, enum i = (a,b)) :
    ∃ R, m.Cong R ∧ m.Separates R ∧ m.Maximal R := by
  classical
  let Stage := { R : Rel V // m.Cong R ∧ m.Separates R }
  have init : m.Cong Eq := by
    constructor
    · exact fun _ => rfl
    · exact fun _ _ e => e.symm
    · exact fun _ _ _ a b => a.trans b
    · rintro _ _ _ _ rfl rfl; rfl
    · exact fun f _ _ e => congrArg (m.ev f) e
  have prop : m.Separates (@Eq V) := nontrivial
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
  let T : Rel V := fun x y => ∃ n, (chain n).val x y
  have sub (n) : Sub (chain n).val T := fun _ _ h => ⟨n,h⟩
  have ct : m.Cong T := by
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
  have pt : m.Separates T := by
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

/- In general no represented identity is available. Use the first projection
   of a pair to supply an unrestricted input to every unary context. -/
variable (m)
def Ctx (f : V → V) := ∃ g, m.pos g ∧ ∀ x, m.ev g x = f (m.ev m.l x)
theorem input : m.Ctx (fun x => x) := ⟨m.l,m.posL,fun _ => rfl⟩
theorem const (a : V) : m.Ctx (fun _ => a) := m.constMap a

variable {m}
theorem Ctx.act {f} (e : m.Ctx f) (g : F) : m.Ctx (fun x => m.ev g (f x)) := by
  obtain ⟨a,pa,ea⟩ := e
  obtain ⟨k,pk,hk⟩ := m.compose g a pa
  exact ⟨k,pk,fun x => by rw [hk,ea]⟩

theorem Ctx.pair {f g} (e : m.Ctx f) (h : m.Ctx g) :
    m.Ctx (fun x => m.pair (f x) (g x)) := by
  obtain ⟨a,pa,ea⟩ := e
  obtain ⟨b,pb,eb⟩ := h
  obtain ⟨k,pk,hk⟩ := m.fork a b pa
  exact ⟨k,pk,fun x => by rw [hk,ea,eb]⟩

theorem Ctx.comp {f g} (e : m.Ctx f) (h : m.Ctx g) :
    m.Ctx (fun x => f (g x)) := by
  obtain ⟨a,pa,ea⟩ := e
  obtain ⟨b,pb,eb⟩ := h
  obtain ⟨p,pp,ep⟩ := m.fork b b pb
  obtain ⟨k,pk,hk⟩ := m.compose a p pp
  exact ⟨k,pk,fun x => by rw [hk,ea,ep,m.left,eb]⟩

theorem Cong.applyCtx (h : m.Cong R) {f} (ef : m.Ctx f) {a b} (e : R a b) :
    R (f a) (f b) := by
  obtain ⟨g,_,hg⟩ := ef
  have t := h.act g (h.pairing e (h.refl m.z))
  rwa [hg,hg,m.left,m.left] at t

theorem Cong.applyGate (h : m.Cong R) {a b c d x y} (e : R a b) (u : R c d) (v : R x y) :
    R (m.gate a c x) (m.gate b d y) :=
  h.act m.d (h.pairing (h.pairing e u) v)

theorem Cong.success (h : m.Cong R) {x y} (e : R x y) (t : V) :
    R (m.gate x y t) t := by
  have u := h.applyGate e (h.refl y) (h.refl t)
  unfold gate at u
  rwa [m.pass] at u

variable (m)
def tag (x : V) := m.pair x m.z
def test (a b t : V) := m.gate (m.tag a) (m.tag b) t

/-- At equality the tagged gate passes w. Otherwise it sends w to z. This proof uses no represented identity assumption. -/
theorem split (h : m.Cong R) (mx : m.Maximal R) (a b : V) :
    (R a b → R (m.test a b m.w) m.w) ∧ (¬ R a b → R (m.test a b m.w) m.z) := by
  constructor
  · exact fun e => h.success (h.pairing e (h.refl m.z)) m.w
  intro ne
  let T : Rel V := fun x y =>
    ∀ f, m.Ctx f → R (m.test a b (f x)) (m.test a b (f y))
  have ct : m.Cong T := by
    constructor
    · exact fun x f _ => h.refl _
    · exact fun _ _ e f hf => h.symm (e f hf)
    · exact fun _ _ _ e k f hf => h.trans (e f hf) (k f hf)
    · intro x y u v e k f hf
      have j := hf.comp (m.input.pair (m.const u))
      have p := hf.comp ((m.const y).pair m.input)
      exact h.trans (e _ j) (k _ p)
    · exact fun g _ _ e f hf => e _ (hf.comp (m.input.act g))
  have rt : Sub R T := fun _ _ e _ hf =>
    h.applyGate (h.refl _) (h.refl _) (h.applyCtx hf e)
  have eq : T a b := by
    intro f hf
    obtain ⟨g,_,hg⟩ := hf
    have e := m.coequal (m.tag a) (m.tag b) g
    rw [hg,hg,tag,tag,m.left,m.left] at e
    change R (m.ev m.d (m.pair (m.pair (m.pair a m.z) (m.pair b m.z)) (f a)))
        (m.ev m.d (m.pair (m.pair (m.pair a m.z) (m.pair b m.z)) (f b)))
    rw [e]
    exact h.refl _
  have all : T m.w m.z := Classical.byContradiction fun prop => ne (mx T ct prop rt eq)
  have r : R (m.test a b m.w) (m.test a b m.z) := all _ m.input
  unfold test gate at r
  rwa [m.null] at r

theorem test_iff (h : m.Cong R) (mx : m.Maximal R)
    (ne : m.Separates R) (a b) :
    R (m.test a b m.w) m.z ↔ ¬ R a b :=
  ⟨fun e eq => ne (h.trans (h.symm ((m.split h mx a b).1 eq)) e),
    (m.split h mx a b).2⟩

/-- Combining the algebraic steps. -/
theorem counted_split (nontrivial : m.w ≠ m.z)
    (enum : Nat → V × V) (onto : ∀ a b, ∃ i, enum i = (a,b)) :
    ∃ T : Rel V, m.Cong T ∧ m.Separates T ∧ m.Maximal T ∧
       ∀ a b, T (m.test a b m.w) m.z ↔ ¬ T a b := by
  obtain ⟨T,h,p,mx⟩ := m.maximal_exists nontrivial enum onto
  exact ⟨T,h,p,mx,m.test_iff h mx p⟩

/-- The two guarded equations do not require a definable function selecting
    a representative witness for every parameter. -/
theorem universal (h : m.Cong R) {q : F → F}
    (pick : ∀ f x, ∃ y, m.gate (m.ev f (m.pair x y)) m.z (m.ev (q f) x) = m.z)
    (check : ∀ f x y, m.gate (m.ev (q f) x) m.z (m.ev f (m.pair x y)) = m.z)
    (f x) : R (m.ev (q f) x) m.z ↔ ∀ y, R (m.ev f (m.pair x y)) m.z := by
  constructor
  · intro z y
    have e := h.success z (m.ev f (m.pair x y))
    rw [check] at e
    exact h.symm e
  · intro all
    obtain ⟨y,hy⟩ := pick f x
    have e := h.success (all y) (m.ev (q f) x)
    rw [hy] at e
    exact h.symm e

/-- An alternative witness design with a normalizing map H. -/
theorem normalized (h : m.Cong R) {q : F → F} {H : F} (hz : m.ev H m.z = m.z)
    (pick : ∀ f x, ∃ y, m.ev (q f) x = m.ev H (m.ev f (m.pair x y)))
    (check : ∀ f x y, m.gate (m.ev (q f) x) m.z (m.ev f (m.pair x y)) = m.z)
    (f x) : R (m.ev (q f) x) m.z ↔ ∀ y, R (m.ev f (m.pair x y)) m.z := by
  constructor
  · intro z y
    have e := h.success z (m.ev f (m.pair x y))
    rw [check] at e
    exact h.symm e
  · intro all
    obtain ⟨y,hy⟩ := pick f x
    rw [hy]
    have e := h.act H (all y)
    rwa [hz] at e

end Data
end Z2Fixed

#print axioms Z2Fixed.Data.counted_split
#print axioms Z2Fixed.Data.universal
#print axioms Z2Fixed.Data.normalized

/-!
The compiler following the maximal congruence. Every term is evaluated in
the raw carrier V. Formula equality is R. Quantifiers on raw representatives
give extensional semantics by Formula.respects. No identity map is required.
The free variable is recovered from the pair of its projections when it is
a pair. The smaller domain used for coding is therefore restricted to pairs.
-/
namespace Z2Fixed
variable {V F : Type}

inductive Term (V F : Type) where
  | var : Nat → Term V F
  | lit : V → Term V F
  | ap : F → Term V F → Term V F
  | pair : Term V F → Term V F → Term V F

inductive Formula (V F : Type) where
  | eq : Term V F → Term V F → Formula V F
  | neg : Formula V F → Formula V F
  | both : Formula V F → Formula V F → Formula V F
  | all : Formula V F → Formula V F

def push {α : Type} (a : α) (ρ : Nat → α) : Nat → α
  | 0 => a
  | n+1 => ρ n

variable (m : Data V F) (R : Data.Rel V)
def Term.val (ρ : Nat → V) : Term V F → V
  | var i => ρ i
  | lit c => c
  | ap f t => m.ev f (t.val ρ)
  | pair t u => m.pair (t.val ρ) (u.val ρ)

def Formula.holds (ρ : Nat → V) : Formula V F → Prop
  | eq t u => R (t.val m ρ) (u.val m ρ)
  | neg A => ¬ A.holds ρ
  | both A B => A.holds ρ ∧ B.holds ρ
  | all A => ∀ y, A.holds (push y ρ)

variable {m R}
theorem Term.respects (t : Term V F) (h : m.Cong R) {ρ σ}
    (e : ∀ i, R (ρ i) (σ i)) : R (t.val m ρ) (t.val m σ) := by
  induction t with
  | var i => exact e i
  | lit c => exact h.refl _
  | ap f t ih => exact h.act f ih
  | pair t u ih jh => exact h.pairing ih jh

theorem Formula.respects (A : Formula V F) (h : m.Cong R) {ρ σ}
    (e : ∀ i, R (ρ i) (σ i)) : A.holds m R ρ ↔ A.holds m R σ := by
  induction A generalizing ρ σ with
  | eq t u =>
    have a := t.respects h e
    have b := u.respects h e
    exact ⟨fun d => h.trans (h.symm a) (h.trans d b),
      fun d => h.trans a (h.trans d (h.symm b))⟩
  | neg A ih => exact not_congr (ih e)
  | both A B ih jh => exact and_congr (ih e) (jh e)
  | all A ih =>
    have p (y) : A.holds m R (push y ρ) ↔ A.holds m R (push y σ) := by
      apply ih
      rintro (_|i)
      · exact h.refl _
      · exact e i
    exact ⟨fun d y => (p y).mp (d y),fun d y => (p y).mpr (d y)⟩

namespace Data
variable (m R)
def Map (g : V → V) := ∃ f, m.pos f ∧ ∀ x, m.ev f x = g x
def Test (p : V → Prop) := ∃ f, m.pos f ∧ ∀ x, R (m.ev f x) m.z ↔ p x
def ForallOp := ∀ f, m.pos f → ∃ g, m.pos g ∧
  ∀ x, R (m.ev g x) m.z ↔ ∀ y, R (m.ev f (m.pair x y)) m.z

variable {m R}
theorem Map.post {a} (h : m.Map a) (f : F) : m.Map (fun x => m.ev f (a x)) := by
  obtain ⟨g,p,e⟩ := h
  obtain ⟨k,q,hk⟩ := m.compose f g p
  exact ⟨k,q,fun x => by rw [hk,e]⟩
theorem Map.pre {a} (h : m.Map a) (f : F) (p : m.pos f) :
    m.Map (fun x => a (m.ev f x)) := by
  obtain ⟨g,_,e⟩ := h
  obtain ⟨k,q,hk⟩ := m.compose g f p
  exact ⟨k,q,fun x => by rw [hk,e]⟩
theorem Map.pair {a b} (ha : m.Map a) (hb : m.Map b) :
    m.Map (fun x => m.pair (a x) (b x)) := by
  obtain ⟨f,p,e⟩ := ha
  obtain ⟨g,_,d⟩ := hb
  obtain ⟨k,q,hk⟩ := m.fork f g p
  exact ⟨k,q,fun x => by rw [hk,e,d]⟩
theorem map_const (m : Data V F) (c) : m.Map (fun _ => c) := m.constMap c
theorem Map.test {a b} (ha : m.Map a) (hb : m.Map b) (t) :
    m.Map (fun x => m.test (a x) (b x) t) := by
  have ta := ha.pair (m.map_const m.z)
  have tb := hb.pair (m.map_const m.z)
  exact ((ta.pair tb).pair (m.map_const t)).post m.d

theorem unequal (h : m.Cong R) (p : m.Separates R) (mx : m.Maximal R)
    {a b} (ha : m.Map a) (hb : m.Map b) : m.Test R (fun x => ¬ R (a x) (b x)) := by
  obtain ⟨f,pos,ef⟩ := ha.test hb m.w
  exact ⟨f,pos,fun x => by rw [ef]; exact m.test_iff h mx p _ _⟩

theorem negated (h : m.Cong R) (p : m.Separates R) (mx : m.Maximal R)
    {a} (ha : m.Test R a) : m.Test R (fun x => ¬ a x) := by
  obtain ⟨f,pos,ef⟩ := ha
  have mf : m.Map (m.ev f) := ⟨f,pos,fun _ => rfl⟩
  obtain ⟨g,pg,eg⟩ := unequal h p mx mf (m.map_const m.z)
  exact ⟨g,pg,fun x => (eg x).trans (not_congr (ef x))⟩

theorem equal (h : m.Cong R) (p : m.Separates R) (mx : m.Maximal R)
    {a b} (ha : m.Map a) (hb : m.Map b) : m.Test R (fun x => R (a x) (b x)) := by
  obtain ⟨f,pos,ef⟩ := negated h p mx (unequal h p mx ha hb)
  exact ⟨f,pos,fun x => (ef x).trans Classical.not_not⟩

theorem conjunction (h : m.Cong R) (p : m.Separates R) (mx : m.Maximal R)
    {a b} (ha : m.Test R a) (hb : m.Test R b) : m.Test R (fun x => a x ∧ b x) := by
  obtain ⟨f,pf,ef⟩ := ha
  obtain ⟨g,pg,eg⟩ := hb
  have mf : m.Map (m.ev f) := ⟨f,pf,fun _ => rfl⟩
  have mg : m.Map (m.ev g) := ⟨g,pg,fun _ => rfl⟩
  obtain ⟨t,pt,et⟩ := equal h p mx (mf.pair mg) (m.map_const (m.pair m.z m.z))
  refine ⟨t,pt,fun x => (et x).trans ?_⟩
  constructor
  · intro e
    have l := h.act m.l e
    have r := h.act m.r e
    rw [m.left,m.left] at l
    rw [m.right,m.right] at r
    exact ⟨(ef x).mp l,(eg x).mp r⟩
  · exact fun e => h.pairing ((ef x).mpr e.1) ((eg x).mpr e.2)
end Data

def extend (m : Data V F) (ρ : V → Nat → V) (x : V) :=
  push (m.ev m.r x) (ρ (m.ev m.l x))
theorem mapped_extend {ρ : V → Nat → V} (hρ : ∀ i, m.Map (fun x => ρ x i)) :
    ∀ i, m.Map (fun x => extend m ρ x i) := by
  rintro (_|i)
  · exact ⟨m.r,m.posR,fun _ => rfl⟩
  · exact (hρ i).pre _ m.posL

theorem Term.compile (t : Term V F) {ρ : V → Nat → V}
    (hρ : ∀ i, m.Map (fun x => ρ x i)) : m.Map (fun x => t.val m (ρ x)) := by
  induction t with
  | var i => exact hρ i
  | lit c => exact m.map_const c
  | ap f t ih => exact ih.post f
  | pair t u ih jh => exact ih.pair jh

theorem Formula.compile (A : Formula V F) (h : m.Cong R) (p : m.Separates R)
    (mx : m.Maximal R) (q : m.ForallOp R) {ρ : V → Nat → V}
    (hρ : ∀ i, m.Map (fun x => ρ x i)) :
    m.Test R (fun x => A.holds m R (ρ x)) := by
  induction A generalizing ρ with
  | eq t u => exact Data.equal h p mx (t.compile hρ) (u.compile hρ)
  | neg A ih => exact Data.negated h p mx (ih hρ)
  | both A B ih jh => exact Data.conjunction h p mx (ih hρ) (jh hρ)
  | all A ih =>
    obtain ⟨f,pf,ef⟩ := ih (mapped_extend hρ)
    obtain ⟨g,pg,eg⟩ := q f pf
    refine ⟨g,pg,fun x => (eg x).trans ?_⟩
    have e (y) : R (m.ev f (m.pair x y)) m.z ↔ A.holds m R (push y (ρ x)) := by
      simpa only [extend,m.left,m.right] using ef (m.pair x y)
    exact ⟨fun k y => (e y).mp (k y),fun k y => (e y).mpr (k y)⟩

def Data.Small (m : Data V F) (H : F) (x : V) :=
  ∃ u v, x = m.pair (m.ev H u) (m.ev H v)

theorem Formula.comprehension (A : Formula V F) (h : m.Cong R) (p : m.Separates R)
    (mx : m.Maximal R) (q : m.ForallOp R) (H : F)
    (distrib : ∀ a b, m.ev H (m.pair a b) = m.pair (m.ev H a) (m.ev H b))
    (codes : ∀ f, m.pos f → ∃ c, ∀ x, m.ev m.d (m.pair c (m.ev H x)) = m.ev f (m.ev H x))
    (ρ : Nat → V) :
    ∃ c, ∀ x, m.Small H x →
      (R (m.ev m.d (m.pair c x)) m.z ↔ A.holds m R (push x ρ)) := by
  let env : V → Nat → V := fun x => push (m.pair (m.ev m.l x) (m.ev m.r x)) ρ
  have envok : ∀ i, m.Map (fun x => env x i) := by
    rintro (_|i)
    · have ml : m.Map (m.ev m.l) := ⟨m.l,m.posL,fun _ => rfl⟩
      exact ml.pair (show m.Map (m.ev m.r) from ⟨m.r,m.posR,fun _ => rfl⟩)
    · exact m.map_const (ρ i)
  obtain ⟨f,pf,ef⟩ := A.compile h p mx q envok
  obtain ⟨c,hc⟩ := codes f pf
  refine ⟨c,?_⟩
  rintro _ ⟨u,v,rfl⟩
  have e := hc (m.pair u v)
  rw [distrib] at e
  rw [e,ef]
  simp only [env,m.left,m.right]

#print axioms Formula.respects
#print axioms Formula.compile
#print axioms Formula.comprehension
end Z2Fixed

namespace Z2Fixed.Data
variable {V F : Type} (m : Data V F) {R : Rel V}

theorem normalized_forall (h : m.Cong R) {q : F → F} {H : F} (hz : m.ev H m.z = m.z)
    (pq : ∀ f, m.pos (q f))
    (pick : ∀ f x, ∃ y, m.ev (q f) x = m.ev H (m.ev f (m.pair x y)))
    (check : ∀ f x y, m.gate (m.ev (q f) x) m.z (m.ev f (m.pair x y)) = m.z) :
    m.ForallOp R :=
  fun f _ => ⟨q f,pq f,m.normalized h hz pick check f⟩

/-- A copy of zero and a successor constructor on the small pairs. -/
def seed : V := m.pair m.z m.z
def succ (a : V) : V := m.pair m.w a

theorem seed_small {H : F} (hz : m.ev H m.z = m.z) : m.Small H m.seed :=
  ⟨m.z,m.z,by rw [hz]; rfl⟩

theorem succ_small {H : F} (hw : m.ev H m.w = m.w)
    (distrib : ∀ a b, m.ev H (m.pair a b) = m.pair (m.ev H a) (m.ev H b))
    {a} (ha : m.Small H a) : m.Small H (m.succ a) := by
  obtain ⟨u,v,rfl⟩ := ha
  exact ⟨m.w,m.pair u v,by rw [hw,distrib]; rfl⟩

theorem succ_ne_seed (h : m.Cong R) (ne : m.Separates R) (a) :
    ¬ R (m.succ a) m.seed := by
  intro e
  have p := h.act m.l e
  unfold succ seed at p
  rw [m.left,m.left] at p
  exact ne p

theorem succ_injective (h : m.Cong R) (a b) :
    R (m.succ a) (m.succ b) ↔ R a b := by
  constructor
  · intro e
    have p := h.act m.r e
    unfold succ at p
    rwa [m.right,m.right] at p
  · exact h.pairing (h.refl m.w)

end Z2Fixed.Data

namespace Z2Fixed
variable {V F : Type}

/-- From algebraic data to a single equality relation and uniform compilation
    of every first-order formula with parameters on the small domain. -/
theorem fixed_comprehension (m : Data V F) (nontrivial : m.w ≠ m.z)
    (enum : Nat → V × V) (onto : ∀ a b, ∃ i, enum i = (a,b))
    (H : F) (hz : m.ev H m.z = m.z)
    (distrib : ∀ a b, m.ev H (m.pair a b) = m.pair (m.ev H a) (m.ev H b))
    (codes : ∀ f, m.pos f → ∃ c, ∀ x, m.ev m.d (m.pair c (m.ev H x)) = m.ev f (m.ev H x))
    (q : F → F) (pq : ∀ f, m.pos (q f))
    (pick : ∀ f x, ∃ y, m.ev (q f) x = m.ev H (m.ev f (m.pair x y)))
    (check : ∀ f x y, m.gate (m.ev (q f) x) m.z (m.ev f (m.pair x y)) = m.z) :
    ∃ R, m.Cong R ∧ m.Separates R ∧ m.Maximal R ∧
      ∀ (A : Formula V F) (ρ : Nat → V), ∃ c, ∀ x, m.Small H x →
        (R (m.ev m.d (m.pair c x)) m.z ↔ A.holds m R (push x ρ)) := by
  obtain ⟨R,h,p,mx⟩ := m.maximal_exists nontrivial enum onto
  exact ⟨R,h,p,mx,fun A => A.comprehension h p mx
    (m.normalized_forall h hz pq pick check) H distrib codes⟩
#print axioms fixed_comprehension
end Z2Fixed
