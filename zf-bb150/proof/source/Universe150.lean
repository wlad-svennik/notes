import PointModel

/-!
A large universe of tagged points with small branching. A table is allowed
an arbitrary Type 0 carrier. A code is the graph of a map on a small family.
The dictionary can refer to points, never to the table being constructed.
-/
namespace Fusion.Universe
noncomputable section
open Classical

inductive P : Type 1
  | o : P
  | pair (x y : P) : P
  | tab (n : Nat) (A : Type) (a : A → P) (book : Nat → Nat → P) : P
  | code (A : Type) (src dst : A → P) : P

open P
structure Family where
  I : Type
  atI : I → P

def InF (x : P) (a : Family) := ∃ i, a.atI i = x
def unitF (x : P) : Family := ⟨Unit,fun _ => x⟩
def joinF (a b : Family) : Family := ⟨a.I ⊕ b.I, Sum.elim a.atI b.atI⟩

def envelope : P → Family
  | .pair _ t => joinF (unitF o) (unitF t)
  | .tab _ A a _ => ⟨A,a⟩
  | _ => unitF o

def project (A : Type) (a : A → P) (x : P) : P :=
  if (∃ i, a i = x) then x else o

def lookup (s y : P) : P :=
  match s with
  | .code _A a b =>
    if h : ∃ i, a i = y then b h.choose else o
  | _ => o

def read (v : P) : P → P
  | .pair s y =>
    match v with
    | .pair x t => if x = pair s y then t else o
    | .tab _ A a _ => project A a (lookup s (read v y))
    | _ => o
  | .tab j B b w =>
    match v with
    | .pair x t => if x = tab j B b w then t else o
    | .tab i A a u => project A a (if j ≤ i then u i j else w i j)
    | _ => o
  | y =>
    match v with
    | .pair x t => if x = y then t else o
    | _ => o

theorem read_pair (x t y) : read (pair x t) y = if x = y then t else o := by
  cases y <;> rfl

theorem read_bound (v y) : read v y = o ∨ InF (read v y) (envelope v) := by
  cases v with
  | pair x t =>
    rw [read_pair]
    split
    · exact .inr ⟨.inr (),rfl⟩
    · exact .inl rfl
  | o => cases y <;> exact .inl rfl
  | code A a b => cases y <;> exact .inl rfl
  | tab n A a u =>
    have pr (z : P) : project A a z = o ∨ InF (project A a z) (envelope (tab n A a u)) := by
      unfold project
      split
      next e => exact .inr e
      · exact .inl rfl
    cases y <;> first | exact .inl rfl | exact pr _

def series (f : P → P) (base : Family) : Nat → Family
  | 0 => joinF (unitF o) base
  | k+1 =>
    let a := series f base k
    let B := fun i => envelope (f (a.atI i))
    ⟨Σ i, (B i).I, fun z => (B z.1).atI z.2⟩

def closure (f : P → P) (base : Family) : Family :=
  ⟨Σ k, (series f base k).I,fun z => (series f base z.1).atI z.2⟩

theorem root_mem (f b) : InF o (closure f b) :=
  ⟨⟨0,.inl ()⟩,rfl⟩
theorem base_mem {x b} (f) (h : InF x b) : InF x (closure f b) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨⟨0,.inr i⟩,rfl⟩
theorem closed {f b x} (hx : InF x (closure f b)) (y) :
    InF (read (f x) y) (closure f b) := by
  rcases read_bound (f x) y with h | h
  · rw [h]; exact root_mem _ _
  obtain ⟨⟨k,i⟩,rfl⟩ := hx
  obtain ⟨j,e⟩ := h
  exact ⟨⟨k+1,⟨i,j⟩⟩,e⟩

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

def table (n : Nat) (a : Family) (w : Nat → Nat → P) := tab n a.I a.atI w

theorem table_range {a : Family} (m : InF o a) (n w y) :
    InF (read (table n a w) y) a := by
  rcases read_bound (table n a w) y with e|e
  · exact e.symm ▸ m
  · exact e

theorem table_action {a : Family} {f} (m : InF o a)
    (h : ∀ x, InF x a → InF (f x) a) (n w y) :
    read (table n a w) (pair (graph a f) y) = f (read (table n a w) y) := by
  have r := table_range m n w y
  have u := lookup_graph r f
  have z := h _ r
  change project a.I a.atI (lookup (graph a f) (read (table n a w) y)) = _
  unfold InF at z
  rw [u,project,ite_eq_left z]

theorem table_cell {a b : Family} {n k : Nat} {w u : Nat → Nat → P} {z}
    (e : (if k ≤ n then w n k else u n k) = z) (hz : InF z a) :
    read (table n a w) (table k b u) = z := by
  change project a.I a.atI (if k ≤ n then w n k else u n k) = z
  unfold InF at hz
  rw [e,project,ite_eq_left hz]

#print axioms table_action
#print axioms graph_mem
end
end Fusion.Universe
