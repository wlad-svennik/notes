import RowTruth

/- Adapted from Fusion Assignment.lean. A key n = cb needs both earlier names.
   Ordinary actions can be restricted to a class of allowed functions.
   The table for i is built at Q(i), using only earlier data. -/
namespace FusionModel
open Points Cascade
universe u
noncomputable section
open Classical

def preimage {X : Type u} (o : X) (f : X → X) (y : X) :=
  if h : ∃ x, f x = y then h.choose else o
theorem preimage_eq {X : Type u} (o : X) (f : X → X) (x) :
    f (preimage o f (f x)) = f x := by
  have h : ∃ t, f t = f x := ⟨x,rfl⟩
  rw [preimage,dite_eq_left h]
  exact h.choose_spec

structure Frame (X : Type u) where
  o : X
  pair : X → X → X
  base : X → X
  fixZero : base o = o
  inv : (X → X) → X → X
  attach : X → X → X
  table : Nat → X → (X → X) → X → (X → X) → X → (X → X) → X
  allowed : (X → X) → Prop
  start : allowed base
  inverse : ∀ {f}, allowed f → allowed (inv f)
  pin : ∀ x, allowed (attach x)
  fork : ∀ {f g}, allowed f → allowed g → allowed (fun t => pair (f t) (g t))
  compose : ∀ {f g}, allowed f → allowed g → allowed (fun t => f (g t))

def lhs (n : Nat) := Axis.args (fun a _ => a) (Cascade.snd n) (fst n)
def rhs (n : Nat) := Axis.args (fun _ b => b) (Cascade.snd n) (fst n)
theorem splitPair (x y) : lhs (pr x y) = x ∧ rhs (pr x y) = y ∧ pr x y % 2 = 1 := by
  simp only [lhs,rhs,Axis.args,pr,(unE _ _).1,(unE _ _).2.1,(unE _ _).2.2,
    and_self]

private theorem pairBelow (x y) : x < pr x y ∧ y < pr x y := by
  have := CountUp.le_left x y
  have := CountUp.le_right x y
  have := CountUp.le_left y x
  have := CountUp.le_right y x
  unfold pr CountUp.E
  omega

theorem sndBefore (x) : Cascade.snd x < Q x := by
  have t : Cascade.snd x ≤ x / 2 := Nat.le_trans (CountUp.left_le _ _) (Nat.le_of_eq (CountUp.pair_unpair (x/2)))
  exact Nat.lt_of_le_of_lt (Nat.le_trans t (Nat.div_le_self _ _)) (pairBelow 0 x).2

theorem fstBefore (x) : fst x < Q x := by
  have t : fst x ≤ x / 2 := Nat.le_trans (CountUp.right_le _ _) (Nat.le_of_eq (CountUp.pair_unpair (x/2)))
  exact Nat.lt_of_le_of_lt (Nat.le_trans t (Nat.div_le_self _ _)) (pairBelow 0 x).2

namespace Frame
variable {X : Type u} (U : Frame X)
structure Name where
  pt : X
  act : X → X
  ok : U.allowed act

def initial : U.Name := ⟨U.o,U.base,U.start⟩
def applyN (a b : U.Name) (j : Nat) : U.Name :=
  if j=0 then ⟨a.act b.pt,U.inv a.act,U.inverse a.ok⟩
  else ⟨a.act b.pt,fun x => a.act (b.act x),U.compose a.ok b.ok⟩
def pairN (a b : U.Name) : U.Name :=
  ⟨U.pair a.pt b.pt,fun x => U.pair (a.act x) (b.act x),U.fork a.ok b.ok⟩
def tableN (i : Nat) (a b c : U.Name) : U.Name :=
  ⟨U.table i a.pt a.act b.pt b.act c.pt c.act,U.attach a.pt,U.pin _⟩

def build (n : Nat) (old : Nat → U.Name) : U.Name :=
  if n=0 then U.initial
  else if n%2=0 then U.applyN (old (Cascade.snd n)) (old (fst n)) (fst n)
  else if lhs n = 0 then U.tableN (rhs n) (old (rhs n)) (old (Cascade.snd (rhs n))) (old (fst (rhs n)))
  else U.pairN (old (lhs n)) (old (rhs n))

def stage (n : Nat) : U.Name :=
  U.build n (fun i => if _h : i < n then stage i else U.initial)
termination_by n

def past (n i : Nat) := if i < n then U.stage i else U.initial
def v (n : Nat) := (U.stage n).pt
def F (n : Nat) := (U.stage n).act
def K (n : Nat) := U.table n (U.v n) (U.F n) (U.v (Cascade.snd n)) (U.F (Cascade.snd n)) (U.v (fst n)) (U.F (fst n))
def T (x y : X) := U.base (U.pair x y)
theorem good (n) : U.allowed (U.F n) := (U.stage n).ok
theorem atStage (n) : U.stage n = U.build n (U.past n) := by rw [stage];rfl
theorem before {i n} (h : i<n) : U.past n i = U.stage i := ite_eq_left h
theorem origin : U.stage 0 = U.initial := by rw [atStage,build,ite_eq_left rfl]
theorem v0 : U.v 0 = U.o := by rw [v,origin];rfl
theorem F0 : U.F 0 = U.base := by rw [F,origin];rfl

theorem even {i j} (h : 0<ap i j) :
    U.stage (ap i j) = U.applyN (U.stage i) (U.stage j) j := by
  have a : i < ap i j := by
    have := CountUp.le_right j i
    unfold ap at *;omega
  have b : j < ap i j := by
    have := CountUp.le_left j i
    unfold ap at *;omega
  obtain ⟨e,f,g⟩ := unI j i
  rw [atStage,build,ite_eq_right (Nat.ne_of_gt h)]
  unfold ap at a b
  simp only [ap,e,f,g,ite_true,U.before a,U.before b]

theorem genuine {i} (h : 0<i) (j) :
    U.stage (pr i j) = U.pairN (U.stage i) (U.stage j) := by
  obtain ⟨a,b⟩ := pairBelow i j
  obtain ⟨e,f,g⟩ := splitPair i j
  rw [atStage,build,ite_eq_right (Nat.ne_of_gt (prpos _ _)),g,ite_eq_right Nat.one_ne_zero,
    e,f,ite_eq_right (Nat.ne_of_gt h),U.before a,U.before b]

theorem reserved (i) :
    U.stage (Q i) = U.tableN i (U.stage i) (U.stage (Cascade.snd i)) (U.stage (fst i)) := by
  obtain ⟨e,f,g⟩ := splitPair 0 i
  unfold Q
  rw [atStage,build,ite_eq_right (Nat.ne_of_gt (prpos _ _)),g,ite_eq_right Nat.one_ne_zero,
    e,f,ite_eq_left rfl,U.before (pairBelow 0 i).2,U.before (show Cascade.snd i < pr 0 i from sndBefore i),
    U.before (show fst i < pr 0 i from fstBefore i)]

theorem application (i j) : U.v (ap i j) = U.F i (U.v j) := by
  by_cases h : 0<ap i j
  · rw [v,U.even h,applyN]; split <;> rfl
  have a := CountUp.le_right j i
  have b := CountUp.le_left j i
  unfold ap at h
  obtain ⟨rfl,rfl⟩ : i=0 ∧ j=0 := by omega
  change U.v 0 = U.F 0 (U.v 0)
  rw [U.v0,U.F0,U.fixZero]
theorem composition (i) {j} (h : 0<j) (x) :
    U.F (ap i j) x = U.F i (U.F j x) := by
  rw [F,U.even (argPos i h),applyN,ite_eq_right (Nat.ne_of_gt h)];rfl
theorem witness {i} (h : 0<i) : U.F (H i) = U.inv (U.F i) := by
  rw [F,H,U.even (apPos h 0),applyN,ite_eq_left rfl];rfl
theorem pairing {i} (h : 0<i) (j) :
    U.v (pr i j) = U.pair (U.v i) (U.v j) := by rw [v,U.genuine h];rfl
theorem paired {i} (h : 0<i) (j x) :
    U.F (pr i j) x = U.pair (U.F i x) (U.F j x) := by rw [F,U.genuine h];rfl
theorem atQ (i) : U.v (Q i) = U.K i := by rw [v,U.reserved];rfl
theorem attached (i x) : U.F (Q i) x = U.attach (U.v i) x := by rw [F,U.reserved];rfl
theorem read {i} (h : 0<i) (j) :
    U.v (Points.T i j) = U.T (U.v i) (U.v j) := by
  rw [Points.T,U.application,U.F0,U.pairing h];rfl

theorem compRow (a b c) (hc : 0<c) : Satisfies U.v (Points.comp a b c) := by
  apply Satisfies.atomEq
  rw [U.application,U.composition a hc,U.application,U.application]
theorem forkRow (a b c) (hc : 0<c) : Satisfies U.v (Points.fork a b c) := by
  apply Satisfies.atomEq
  rw [U.pairing (apPos hc b),U.application,U.application,U.application,U.paired hc]
theorem separate (h : U.o ≠ U.K 0) : U.v 0 ≠ U.v 1 := by
  rw [v0,show 1=Q 0 from rfl,atQ]
  exact h
end Frame
end
end FusionModel
