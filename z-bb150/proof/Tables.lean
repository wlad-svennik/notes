import PrefixRows

/- Valuation of Z150. Adapted from the Fusion ZF145 table construction.
   A table for c is closed under pairing and two output envelopes, even
   when either input supplied to the table is unrelated to a name. -/
namespace FusionModel
open Points Classical
universe u

theorem sliceRows {X : Type u} {U : Frame X} (L : PrefixLaws U)
    (law : ∀ c, 0<c → ∀ b y,
      let s := U.T (U.K c) (U.K (ap c b))
      let v := U.T (U.T (U.K c) y) (U.v b)
      let h := if U.v c = U.v b then U.F c (U.v b) else U.o
      U.T s v = U.pair (U.T (U.F c h) (U.F b v)) v) : Rows U.v := by
  apply L.rows
  intro a b c hc
  unfold storage
  dsimp only
  apply Satisfies.atomEq
  rw [U.pairing (tpos _ _), U.read (i:=T (Q c) (Q (ap c b))) (tpos _ _),
    U.read (i:=ap c (D c b (ap c b))) (apPos hc _),
    U.application c (D c b (ap c b)), L.gateAt hc, U.application c b, U.application b,
    U.read (i:=T (Q c) a) (tpos _ _), U.read (i:=Q c) (prpos _ _),
    U.read (i:=Q c) (prpos _ _), U.atQ, U.atQ]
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

/-- The indices of the finite pairing closure stay in Type. -/
inductive Tree (A : Type) : Type
  | leaf (i : A)
  | fork (l r : Tree A)

def eval (a : Family) : Tree a.I → P
  | .leaf i => a.atI i
  | .fork x y => pair (eval a x) (eval a y)

def seed (x : P) (f : P → P) :=
  joinF (unitF o) (joinF (envelope (f (f x))) (envelope (f o)))
def active (x : P) (f : P → P) : Family :=
  ⟨Tree (seed x f).I, eval (seed x f)⟩

theorem root_mem (x f) : InF o (active x f) := ⟨.leaf (.inl ()),rfl⟩
theorem pair_mem {x f a b} (h : InF a (active x f)) (j : InF b (active x f)) :
    InF (pair a b) (active x f) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := j
  exact ⟨.fork u v,rfl⟩

def entry (x : P) (f : P → P) (y : P) (g : P → P) (v : P) :=
  pair (read (f (if x=y then f y else o)) (g v)) v

theorem closed (x f y g v) (hv : InF v (active x f)) :
    InF (entry x f y g v) (active x f) := by
  apply pair_mem _ hv
  by_cases e : x = y
  · subst y
    rw [ite_eq_left rfl]
    rcases read_bound (f (f x)) (g v) with t|⟨i,t⟩
    · rw [t];exact root_mem _ _
    · exact ⟨.leaf (.inr (.inl i)),t⟩
  · rw [ite_eq_right e]
    rcases read_bound (f o) (g v) with t|⟨i,t⟩
    · rw [t];exact root_mem _ _
    · exact ⟨.leaf (.inr (.inr i)),t⟩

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

def tableAt (n : Nat) (x : P) (f : P → P) (u : P) (g : P → P) (y : P) (k : P → P) : P :=
  tab n (active x f).I (active x f).atI (graph (active u g) (entry u g y k))

theorem twice (n x f u g y k a b) :
    InF (read (read (tableAt n x f u g y k) a) b) (active x f) := by
  rcases read_bound (tableAt n x f u g y k) a with e|e
  · rw [e];exact root_mem _ _
  · exact read_code (root_mem x f) e b

theorem cell (n j x f u g y k t h a b) :
    read (tableAt n x f u g y k) (tableAt j t h x f a b) =
      graph (active x f) (entry x f a b) := by
  let book := graph (active x f) (entry x f a b)
  change (if InF book (codes (active x f)) then book else o) = book
  exact ite_eq_left (graph_mem (closed x f a b))

def frame : Frame P where
  o := o
  pair := P.pair
  base := base
  fixZero := rfl
  inv := fun f z => match z with | .pair x _ => FusionModel.preimage o f x | _ => o
  attach := P.pair
  table := tableAt
  allowed := fun _ => True
  start := trivial
  inverse := fun _ => trivial
  pin := fun _ => trivial
  fork := fun _ _ => trivial
  compose := fun _ _ => trivial

theorem laws : PrefixLaws frame where
  diff := fun e => P.noConfusion (show o=tableAt 0 (frame.v 0) (frame.F 0) (frame.v (Cascade.snd 0)) (frame.F (Cascade.snd 0)) (frame.v (Cascade.fst 0)) (frame.F (Cascade.fst 0)) from e)
  attach := fun _ _ => rfl
  gate := fun _ _ _ => rfl
  inv := fun {f} _ x _ => preimage_eq o f x

theorem rows : Rows frame.v := by
  apply sliceRows laws
  intro c _ b y
  have label : frame.T (frame.K c) (frame.K (ap c b)) =
      graph (active (frame.v c) (frame.F c)) (entry (frame.v c) (frame.F c) (frame.v b) (frame.F b)) := by
    have e : Cascade.snd (ap c b) = c := (Cascade.unI b c).2.1
    have e' : Cascade.fst (ap c b) = b := (Cascade.unI b c).1
    unfold Frame.K
    rw [e,e']
    exact cell c (ap c b) (frame.v c) (frame.F c) (frame.v (Cascade.snd c)) (frame.F (Cascade.snd c))
      (frame.v (Cascade.fst c)) (frame.F (Cascade.fst c)) (frame.v (ap c b)) (frame.F (ap c b)) (frame.v b) (frame.F b)
  let v := frame.T (frame.T (frame.K c) y) (frame.v b)
  have hv : InF v (active (frame.v c) (frame.F c)) :=
    twice c (frame.v c) (frame.F c) (frame.v (Cascade.snd c)) (frame.F (Cascade.snd c))
      (frame.v (Cascade.fst c)) (frame.F (Cascade.fst c)) y (frame.v b)
  change read (frame.T (frame.K c) (frame.K (ap c b))) v =
    entry (frame.v c) (frame.F c) (frame.v b) (frame.F b) v
  rw [label,read_graph hv (closed _ _ _ _ _ hv)]

theorem separated : frame.v 0 ≠ frame.v 1 := frame.separate laws.diff
end
end Tables
theorem has_valuation : HasValuation := shrink Tables.rows Tables.separated
end FusionModel
#print axioms FusionModel.Tables.rows
#print axioms FusionModel.has_valuation
