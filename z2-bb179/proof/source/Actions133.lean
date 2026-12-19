import Port133
namespace Ranked133
open Port133
open CountUp (I E pair unpair stack unpair_pair pair_unpair rest_le)
open Gate42 (Generated)

structure M where
  t : Nat
  s : List Nat
  h : Nat
  p : Nat

inductive Cmd where
  | man (d : Nat)
  | mode (d : Nat)
  | ax (d k : Nat)

abbrev Word := List Cmd

def gen (h u : Nat) : Nat → List Nat
  | 0 => Gate42.chunk 0 u (h+1)
  | k+1 => gen (h+1) u k ++ Gate42.kept (k+1) u (h+1)

def feed (t : Nat) (l : List Nat) : M := ⟨t,l.tail,l.headD 0,0⟩
def step (m : M) : Cmd → M
  | .man d => {feed m.t m.s with p := m.p+d}
  | .mode d => feed (if m.h = E m.t (m.p+d) then m.p+d else 0) m.s
  | .ax d k => feed 0 (gen m.h (m.p+d) k ++ E 0 m.h :: m.t :: m.s)

def initial : M := ⟨0,[],0,0⟩
def run (m : M) : Word → M
  | [] => m
  | c :: w => run (step m c) w

@[simp] theorem run_app (m : M) (v w : Word) :
    run m (v ++ w) = run (run m v) w := by
  induction v generalizing m with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem genlen (h u k) : (gen h u k).length = 16*k+15 := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [gen,List.length_append,ih]
    rw [show (Gate42.kept (k+1) u (h+1)).length = 16 by rfl]
    omega

theorem axlen (m : M) (d k : Nat) : (step m (.ax d k)).s.length = 16*k+16+m.s.length := by
  simp only [step,feed,List.length_tail,List.length_append,genlen,List.length_cons]
  omega

def put : Cmd → Nat → Nat
  | .man d,r => pair 0 (pair d r)
  | .mode d,r => pair 1 (pair d r)
  | .ax d k,r => pair (k+2) (pair d r)

def fetch (n : Nat) : Cmd × Nat :=
  let a := unpair n
  let b := unpair a.2
  match a.1 with
  | 0 => (.man b.1,b.2)
  | 1 => (.mode b.1,b.2)
  | k+2 => (.ax b.1 k,b.2)

@[simp] theorem fetch_put (c r) : fetch (put c r) = (c,r) := by
  cases c <;> simp [put,fetch]

theorem put_fetch (n) : put (fetch n).1 (fetch n).2 = n := by
  have h := pair_unpair (unpair n).2
  simp only [fetch]
  split <;> rename_i e <;> simp only [put,h,←e,pair_unpair]
  exact (congrArg (fun k => pair k (unpair n).2) e.symm).trans (pair_unpair n)

theorem fetch_rest (n) : (fetch n).2 = (unpair (unpair n).2).2 := by
  simp only [fetch]
  split <;> rfl

theorem fetch_le (n) : (fetch n).2 ≤ n := by
  rw [fetch_rest]
  exact Nat.le_trans (rest_le _) (rest_le _)

inductive Horn : Nat → Prop
| atom (x y) : Horn (I x y)
| arrow (x y z) : Horn z → Horn (E (I x y) z)
theorem shape {a b} (h : Horn (E a b)) : a%2=0 ∧ Horn b := by
 generalize t : E a b = n at h
 cases h with
 | atom x y =>
   have s := (Cascade.unI x y).2.2
   have f := (Cascade.unE a b).2.2
   omega
 | arrow x y z g =>
   have p := (Cascade.unE a b).1
   have q := (Cascade.unE a b).2.1
   rw [t,(Cascade.unE (I x y) z).1] at p
   rw [t,(Cascade.unE (I x y) z).2.1] at q
   exact ⟨p ▸ (Cascade.unI x y).2.2,q ▸ g⟩
theorem horn {n} (h : Gate42.Generated n) : Horn n := by
 induction h with
 | zero => exact .atom 0 0
 | det _ _ g _ => exact (shape g).2
 | row a b c n _ h =>
   have inner (z) (g : z ∈ Gate42.chunk a b c) : Horn z := by
     simp only [Gate42.chunk,List.mem_cons,List.not_mem_nil,or_false] at g
     rcases g with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
     · exact (.atom _ _)
     · exact (.atom _ _)
     · exact (.atom _ _)
     · exact (.atom _ _)
     · exact (.atom _ _)
     · exact (.atom _ _)
     · exact (.atom _ _)
     · exact (.atom _ _)
     · exact (.arrow _ _ _ (.arrow _ _ _ (.atom _ _)))
     · exact (.atom _ _)
     · exact (.atom _ _)
     · exact (.atom _ _)
     · exact (.arrow _ _ _ (.atom _ _))
     · exact (.atom _ _)
     · exact (.atom _ _)
   unfold Gate42.kept at h
   split at h
   · exact inner _ h
   · rcases List.mem_cons.mp h with e|e
     · subst n
       exact (.arrow _ _ _ (.atom _ _))
     · exact inner _ e


inductive Safe : Nat → Prop
  | old {n} : Generated n → Safe n
  | header {n} : Safe n → Safe (E 0 n)

theorem Safe.even {n} (h : Safe n) (e : n%2=0) : Generated n := by
  cases h with
  | old g => exact g
  | @header x _ =>
    have := (Cascade.unE 0 x).2.2
    omega

theorem Safe.apply {a b} (h : Safe (E a b)) (g : Safe a) : Safe b := by
  generalize e : E a b = n at h
  cases h with
  | old z =>
    rw [← e] at z
    exact .old (.det z (g.even (shape (horn z)).1))
  | @header x z =>
    have b1 := (Cascade.unE a b).2.1
    rw [e, (Cascade.unE 0 x).2.1] at b1
    exact b1 ▸ z

def good (m : M) := Safe m.t ∧ Safe m.h ∧ ∀ x ∈ m.s, Safe x
def pack (m : M) : Reg := ⟨m.t,stack m.s,m.h,m.p⟩
def flag (m : M) : Cmd → Bool
  | .man _ => decide (m.h = 2)
  | _ => false
def Hit (m : M) (w : Word) := ∃ (v w' : Word) (d : Nat),
    w = v ++ (.man d :: w') ∧ ((run m v).h = 2)

#print axioms put_fetch
#print axioms axlen
end Ranked133
