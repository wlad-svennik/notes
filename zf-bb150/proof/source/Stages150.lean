import Universe150
namespace Fusion.Universe
noncomputable section
open Classical Gate42 RawImage P
open Cascade (fst snd unI unE smaller)
set_option maxHeartbeats 3000000

structure Name where
  point : P
  act : P → P

structure Stage where
  name : Name
  fam : Family
  book : Nat → Nat → P

def Stage.tag (s : Stage) (i : Nat) := table i s.fam s.book
def baseAct : P → P
  | .pair x y => read x y
  | _ => o
def firstAct : P → P
  | .pair x _ => x
  | _ => o
def sectionOf (f : P → P) (x : P) :=
  if h : ∃ y, f y = x then h.choose else o

theorem section_law (f : P → P) (x) : f (sectionOf f (f x)) = f x := by
  have e : ∃ y, f y = f x := ⟨x,rfl⟩
  rw [sectionOf,dite_eq_left e]
  exact e.choose_spec

def datum (n : Nat) (old : Nat → Stage) : Name :=
  if n=0 then ⟨o,baseAct⟩
  else
    let i := snd n
    let j := fst n
    let x := (old i).name
    let y := (old j).name
    if n%2=0 then
      ⟨x.act y.point, if j=0 then sectionOf x.act else fun t => x.act (y.act t)⟩
    else if i=0 then
      ⟨(old j).tag j, if j=0 then firstAct else fun t => pair y.point t⟩
    else ⟨pair x.point y.point,fun t => pair (x.act t) (y.act t)⟩

def operation (s : Stage) (g : P → P) := fun t => read (s.name.act t) (g t)
def entry (s : Stage) (g : P → P) := graph s.fam (operation s g)
def assemble (n : Nat) (old : Nat → Stage) : Stage :=
  let z := datum n old
  ⟨z, closure z.act (codes (old (snd n)).fam),
    fun r j => entry (old (snd r)) (if j=n then z.act else (old j).name.act)⟩

def emptyStage : Stage := ⟨⟨o,baseAct⟩,unitF o,fun _ _ => o⟩

def stage (n : Nat) : Stage :=
  assemble n (fun j => if _h : j<n then stage j else emptyStage)
termination_by n

def past (n j : Nat) := if j<n then stage j else emptyStage
def pt (i) := (stage i).name.point
def act (i) := (stage i).name.act
def K (i) := (stage i).tag i
theorem before {j n} (h : j<n) : past n j = stage j := ite_eq_left h

theorem build (n) : stage n = assemble n (past n) := by
  rw [stage];rfl
theorem name_eq (n) : (stage n).name = datum n (past n) := by
  rw [build];rfl
theorem family_eq (n) :
    (stage n).fam = closure (act n) (codes (past n (snd n)).fam) := by
  unfold act
  rw [name_eq, build];rfl

theorem origin : (stage 0).name = ⟨o,baseAct⟩ := by
  rw [name_eq,datum,ite_eq_left rfl]

theorem even {f x} (p : 0 < an f x) :
    (stage (an f x)).name =
     ⟨act f (pt x), if x=0 then sectionOf (act f) else fun t => act f (act x t)⟩ := by
  have ⟨a,b,c⟩ := unI x f
  have ⟨u,v⟩ := smaller _ p
  change fst (an f x) = x at a
  change snd (an f x) = f at b
  change an f x % 2 = 0 at c
  rw [a] at u
  rw [b] at v
  rw [name_eq,datum,ite_eq_right (Nat.ne_of_gt p)]
  simp only [a,b,c,ite_true,before u,before v]
  rfl

theorem odd (f x) :
    (stage (pn f x)).name =
      if f=0 then ⟨K x, if x=0 then firstAct else fun t => pair (pt x) t⟩
      else ⟨pair (pt f) (pt x),fun t => pair (act f t) (act x t)⟩ := by
  have p := posE f x
  have ⟨a,b,c⟩ := unE x f
  have ⟨u,v⟩ := smaller _ p
  change fst (pn f x) = x at a
  change snd (pn f x) = f at b
  change pn f x % 2 = 1 at c
  rw [a] at u
  rw [b] at v
  rw [name_eq,datum,ite_eq_right (Nat.ne_of_gt p)]
  simp only [a,b,c,before u,before v,Nat.one_ne_zero,ite_false]
  rfl

theorem atQ (i) : pt (Q i) = K i := by
  unfold pt Q
  rw [odd,ite_eq_left rfl]
theorem act_zero : act 0 = baseAct := by unfold act;rw [origin]
theorem act_one : act 1 = firstAct := by
  change (stage (pn 0 0)).name.act = _
  rw [odd,ite_eq_left rfl]
  rfl

theorem hid (i) : snd (H i) = i := (unI 0 i).2.1
theorem later {i} (p : 0 < i) : i < H i := by
  have t := (smaller (H i) (posI 0 p)).2
  rwa [hid] at t

theorem stored {i n} (p : 0<i) (h : H i ≤ n) {j} (hj : j ≤ n) :
    (stage n).book (H i) j = entry (stage i) (act j) := by
  have e := Nat.lt_of_lt_of_le (later p) h
  rw [build n]
  change entry (past n (snd (H i))) (if j=n then (datum n (past n)).act else
    (past n j).name.act) = _
  rw [hid,before e]
  by_cases k : j=n
  · subst j; rw [ite_eq_left rfl,← name_eq];rfl
  · rw [ite_eq_right k,before (Nat.lt_of_le_of_ne hj k)];rfl

theorem maps_into (i j x) (m : InF x (stage i).fam) :
    InF (operation (stage i) (act j) x) (stage i).fam := by
  rw [family_eq] at m ⊢
  exact closed m _

theorem slot {i} (p : 0<i) (j) :
    read (K (H i)) (K j) = entry (stage i) (act j) := by
  apply table_cell
  · split
    next h => exact stored p (Nat.le_refl _) h
    next h => exact stored p (Nat.le_of_not_ge h) (Nat.le_refl _)
  · rw [family_eq,hid,before (later p)]
    exact base_mem _ (graph_mem (maps_into i j))

theorem realization {i} (p : 0<i) (j y) :
    read (K i) (pair (read (K (H i)) (K j)) y) =
      read (act i (read (K i) y)) (act j (read (K i) y)) := by
  rw [slot p]
  have h : InF o (stage i).fam := by rw [family_eq];exact root_mem _ _
  exact table_action h (maps_into i j) i (stage i).book y

#print axioms realization
end
end Fusion.Universe
