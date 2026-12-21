import PrefixRows

/- Each table carries a small family closed under its action followed
   by reading, and a graph for the parent family. The second read always
   lands in the family, even on arbitrary inputs to the first read. -/
namespace FusionModel
open Points
universe u

theorem sliceRows {X : Type u} {U : Frame X} (L : PrefixLaws U)
    (law : ∀ c, 0<c → ∀ b y,
      let s := U.T (U.K c) (U.K (pr c b))
      let v := U.T (U.T (U.K c) y) (U.v b)
      U.T s v = U.T (U.F c v) (U.F b v)) : Rows U.v := by
  apply L.rows
  intro a b c hc
  unfold storage
  dsimp only
  apply Satisfies.atomEq
  rw [U.application,U.read (i:=T (Q c) (Q (pr c b))) (tpos _ _),
      U.read (i:=T (Q c) a) (tpos _ _), U.read (i:=Q c) (prpos _ _),
      U.read (i:=Q c) (prpos _ _), U.atQ,U.atQ]
  have t (v) : U.F (T c b) v = U.T (U.F c v) (U.F b v) := by
    rw [T,U.composition 0 (j:=pr c b) (prpos _ _),U.F0,U.paired hc];rfl
  rw [t]
  exact law c hc b (U.v a)

namespace Tables
noncomputable section
open Classical

inductive P : Type 1
  | o : P
  | pair (x y : P) : P
  | tab (n : Nat) (A : Type) (a : A → P) (book : P) : P
  | code (A : Type) (src dst : A → P) : P

open P
structure Family where
  I : Type
  atI : I → P

def InF (x : P) (a : Family) := ∃ i, a.atI i = x
def unitF (x : P) : Family := ⟨Unit,fun _ => x⟩
def joinF (a b : Family) : Family := ⟨a.I ⊕ b.I, Sum.elim a.atI b.atI⟩

def project (A : Type) (a : A → P) (x : P) : P :=
  if (∃ i, a i = x) then x else o

def lookup (s y : P) : P :=
  match s with
  | .code _A a b =>
    if h : ∃ i, a i = y then b h.choose else o
  | _ => o

def graph (a : Family) (f : P → P) : P :=
  code a.I a.atI (fun i => f (a.atI i))
def codes (a : Family) : Family :=
  ⟨a.I → a.I, fun s => code a.I a.atI (fun i => a.atI (s i))⟩

theorem graph_mem {a : Family} {f} (h : ∀ x, InF x a → InF (f x) a) :
    InF (graph a f) (codes a) := by
  have e (i : a.I) := h _ ⟨i,rfl⟩
  exact ⟨fun i => (e i).choose,congrArg (code a.I a.atI) (funext fun i => (e i).choose_spec)⟩

theorem lookup_graph {x a} (h : InF x a) (f) : lookup (graph a f) x = f x := by
  unfold InF at h
  simp only [graph,lookup,dite_eq_left h]
  exact congrArg f h.choose_spec

def envelope : P → Family
  | .pair _ t => joinF (unitF o) (unitF t)
  | .tab _ A a _ => codes ⟨A,a⟩
  | .code A a _ => ⟨A,a⟩
  | .o => unitF o

def read (s y : P) : P :=
  match s with
  | .o => o
  | .pair x t => if x=y then t else o
  | .tab _ A a _ =>
    match y with
    | .tab _ _ _ book => if InF book (codes ⟨A,a⟩) then book else o
    | _ => o
  | .code A a b => project A a (lookup (code A a b) y)

theorem read_bound (v y) : read v y = o ∨ InF (read v y) (envelope v) := by
  cases v with
  | pair x t =>
    simp only [read]
    split
    · exact .inr ⟨.inr (),rfl⟩
    · exact .inl rfl
  | o => exact .inl rfl
  | code A a b =>
    simp only [read,project]
    split
    next e => exact .inr e
    · exact .inl rfl
  | tab n A a u =>
    cases y <;> try exact .inl rfl
    simp only [read]
    split
    next e => exact .inr e
    · exact .inl rfl

def series (f : P → P) : Nat → Family
  | 0 => unitF o
  | k+1 =>
    let a := series f k
    let B := fun i => envelope (f (a.atI i))
    ⟨Σ i, (B i).I, fun z => (B z.1).atI z.2⟩

def active (f : P → P) : Family :=
  ⟨Σ k, (series f k).I,fun z => (series f z.1).atI z.2⟩

theorem root_mem (f) : InF o (active f) := ⟨⟨0,()⟩,rfl⟩
theorem closed {f x} (hx : InF x (active f)) (y) :
    InF (read (f x) y) (active f) := by
  rcases read_bound (f x) y with h | h
  · rw [h]; exact root_mem _
  obtain ⟨⟨k,i⟩,rfl⟩ := hx
  obtain ⟨j,e⟩ := h
  exact ⟨⟨k+1,⟨i,j⟩⟩,e⟩

theorem read_code {a : Family} {s} (m : InF o a) (h : InF s (codes a)) (y) :
    InF (read s y) a := by
  obtain ⟨σ,rfl⟩ := h
  rcases read_bound ((codes a).atI σ) y with e|e
  · rw [e]; exact m
  · exact e

theorem read_graph {a : Family} {f : P → P} {x} (hx : InF x a) (hf : InF (f x) a) :
    read (graph a f) x = f x := by
  change project a.I a.atI (lookup (graph a f) x) = _
  unfold InF at hf
  rw [lookup_graph hx,project,ite_eq_left hf]

def base : P → P
  | .pair x y => read x y
  | _ => o

def tableAt (n : Nat) (f g : P → P) : P :=
  tab n (active f).I (active f).atI (graph (active g) (fun x => base (f x)))

theorem twice (n f g y z) :
    InF (read (read (tableAt n f g) y) z) (active f) := by
  rcases read_bound (tableAt n f g) y with e|e
  · rw [e];exact root_mem _
  · exact read_code (root_mem f) e z

theorem cell (n j f g k)
    (h : ∀ x, InF x (active f) → InF (base (k x)) (active f)) :
    read (tableAt n f g) (tableAt j k f) = graph (active f) (fun x => base (k x)) := by
  let book := graph (active f) (fun x => base (k x))
  change (if InF book (codes (active f)) then book else o) = book
  exact ite_eq_left (graph_mem h)

def frame : Frame P where
  o := o
  pair := P.pair
  base := base
  fixZero := rfl
  inv := fun f z => match z with | .pair x _ => FusionModel.preimage o f x | _ => o
  attach := P.pair
  table := fun n _ f g => tableAt n f g
  allowed := fun _ => True
  start := trivial
  inverse := fun _ => trivial
  pin := fun _ => trivial
  fork := fun _ _ => trivial
  compose := fun _ _ => trivial

theorem laws : PrefixLaws frame where
  diff := fun e => P.noConfusion (show o=tableAt 0 (frame.F 0) (frame.F (Cascade.snd 0)) from e)
  attach := fun _ _ => rfl
  gate := fun _ _ _ => rfl
  inv := fun {f} _ x _ => preimage_eq o f x

theorem rows : Rows frame.v := by
  apply sliceRows laws
  intro c hc b y
  have operation (x) : base (frame.F (pr c b) x) = read (frame.F c x) (frame.F b x) := by
    rw [frame.paired hc];rfl
  have h (x) (hx : InF x (active (frame.F c))) :
      InF (base (frame.F (pr c b) x)) (active (frame.F c)) := by
    rw [operation];exact closed hx _
  have label : frame.T (frame.K c) (frame.K (pr c b)) =
      graph (active (frame.F c)) (fun x => base (frame.F (pr c b) x)) := by
    have e : Cascade.snd (pr c b) = c := (Cascade.unE b c).2.1
    change read (tableAt c (frame.F c) (frame.F (Cascade.snd c)))
      (tableAt (pr c b) (frame.F (pr c b)) (frame.F (Cascade.snd (pr c b)))) = _
    rw [e]
    exact cell _ _ _ _ _ h
  let v := frame.T (frame.T (frame.K c) y) (frame.v b)
  have hv : InF v (active (frame.F c)) := twice c (frame.F c) (frame.F (Cascade.snd c)) y (frame.v b)
  change read (frame.T (frame.K c) (frame.K (pr c b))) v = read (frame.F c v) (frame.F b v)
  rw [label,read_graph hv (h _ hv),operation]

theorem separated : frame.v 0 ≠ frame.v 1 := frame.separate laws.diff
end
end Tables
theorem has_valuation : HasValuation := shrink Tables.rows Tables.separated
end FusionModel
#print axioms FusionModel.Tables.rows
#print axioms FusionModel.has_valuation
