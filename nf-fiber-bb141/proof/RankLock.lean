import RankPlay
namespace RankField
open CountUp (pair I E)
open FixedFields (half tail)
open Ranked133 (gen M feed seed tail_cap budget_square budget)
set_option maxHeartbeats 2500000

/-- During a sequence of positive fields, MODE cannot turn a zero top
into a positive one when the current cache entry is locked. -/
def Locked (y : Nat) := ∀ d : Nat, y=E 0 d → d=0

theorem lock_zero : Locked 0 := by intro d h; unfold E at h;omega
theorem lock_atom (a b : Nat) : Locked (I a b) := by
  intro d e
  have v := (Cascade.unI a b).2.2
  rw [e] at v
  have := (Cascade.unE 0 d).2.2
  omega

theorem lock_arrow {a : Nat} (p : 0<a) (b : Nat) : Locked (E a b) := by
  intro d e
  have v := (Cascade.unE a b).1
  rw [e,(Cascade.unE 0 d).1] at v
  omega

theorem lock_gen (h u k : Nat) (hu : 0<u) : ∀ y ∈ gen h u k, Locked y := by
  have allc (a c : Nat) (pc : 0<c) (x) (q : x ∈ Shared.chunk a u c) : Locked x := by
    simp only [Shared.chunk,List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl|rfl|rfl|rfl|rfl|rfl
    · exact lock_arrow (a:=I a u) (by have := CountUp.le_right a u;omega) _
    · exact lock_atom _ _
    · exact lock_arrow (a:=I u c) (by have := CountUp.le_right u c;omega) _
    · exact lock_atom _ _
    · exact lock_arrow (a:=I a u) (by have := CountUp.le_right a u;omega) _
    · exact lock_atom _ _
  induction k generalizing h with
  | zero => exact allc _ _ (Nat.zero_lt_succ _)
  | succ k ih =>
    intro y hy
    rw [gen] at hy
    rcases List.mem_append.mp hy with p | p
    · exact ih _ _ p
    simp only [Shared.kept,Nat.succ_ne_zero,ite_false,List.mem_cons] at p
    rcases p with rfl | p
    · exact lock_atom _ _
    · exact allc _ _ (Nat.zero_lt_succ _) _ p

def Silent (m : M) := m.t=0 ∧ ∀ y ∈ m.h::m.s, Locked y

theorem silent_load {d : Nat} (u : 0<d) (k : Nat) :
    Silent (tick (seed (k+1)) (d+1)) := by
  rw [seed,ax]
  have lock1 : Locked (E 0 0) := by
    intro d e
    have v := (Cascade.unE 0 0).2.1
    rw [e,(Cascade.unE 0 d).2.1] at v
    omega
  have a : ∀ y ∈ gen 0 d k ++ [E 0 0,0], Locked y := by
    intro y h
    rcases List.mem_append.mp h with q|q
    · exact lock_gen 0 d k u _ q
    simp only [List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl|rfl
    · exact lock1
    · exact lock_zero
  constructor
  · rfl
  · generalize gen 0 d k ++ [E 0 0,0] = l at a ⊢
    cases l with
    | nil => simp [feed,lock_zero]
    | cons x l => exact a

theorem Silent.pop {m : M} (q : Silent m) (d : Nat) (p : d=0 ∨ m.p=0) :
    Silent (tick m d) := by
  obtain ⟨t,l,h,b⟩ := m
  obtain ⟨eq,hi⟩ := q
  change t=0 at eq
  subst t
  have old : Locked h := hi _ List.mem_cons_self
  have tl : ∀ y ∈ (l.headD 0)::l.tail, Locked y := by
    cases l with
    | nil => simp [lock_zero]
    | cons x l => exact fun y hy => hi _ (List.mem_cons_of_mem _ hy)
  cases d with
  | zero => rw [man];exact ⟨rfl,tl⟩
  | succ d =>
    have ep : b=0 := p.resolve_left (Nat.succ_ne_zero _)
    subst b
    rw [mode]
    refine ⟨?_,tl⟩
    dsimp
    split
    · exact old _ (by assumption)
    · rfl

theorem Silent.one {m : M} (q : Silent m) (d : Nat) : (tick m d).t = 0 := by
  by_cases h : d=0 ∨ m.p=0
  · exact (q.pop d h).1
  obtain ⟨t,l,b,p⟩ := m
  cases d <;> cases p <;> simp at h
  rw [ax];rfl

theorem Silent.bound {m x w r} (q : Silent m) (p : m.p = 0) (e : Ends m x w r) :
    (exec m w).t ≤ tail (tail x) := by
  cases e with
  | last => rw [exec,exec,q.one];omega
  | more _ e =>
    have a := q.pop (read x) (.inr p)
    rw [exec]
    cases e with
    | last => rw [exec,exec,a.one];omega
    | more _ e =>
      rw [exec]
      have b := e.bound
      rwa [a.one,Nat.zero_add] at b

theorem weak_first (h u k : Nat) :
    ∀ d : Nat, d<4 → (gen h u k ++ [0]).headD 0=E 0 d → d=0 := by
  induction k generalizing h with
  | zero =>
    intro d hd e
    change Gate42.rF 0 u (h+1) = E 0 d at e
    have v := (Cascade.unE (I 0 u) (I (I 0 (h+1)) (I u (h+1)))).2.1
    rw [←show Gate42.rF 0 u (h+1) = E (I 0 u) (I (I 0 (h+1)) (I u (h+1))) from rfl,
      e,(Cascade.unE 0 d).2.1] at v
    have := CountUp.le_right u (h+1)
    have := CountUp.le_right (I 0 (h+1)) (I u (h+1))
    omega
  | succ k ih =>
    rw [gen,List.append_assoc]
    have z := ih (h+1)
    cases eq : gen (h+1) u k with
    | nil => exact False.elim ((by have := genlen (h+1) u k; rw [eq,List.length_nil] at this;
                                   have := count_pos k;omega : False))
    | cons a l => rw [eq] at z;exact z

def Weak (m : M) := m.t=0 ∧ ∀ d : Nat, d<4 → m.h=E 0 d → d=0

theorem Silent.weak {m : M} (q : Silent m) : Weak m :=
  ⟨q.1,fun d _ e => q.2 _ List.mem_cons_self d e⟩

theorem Silent.nextWeak {m : M} (q : Silent m) (d : Nat) : Weak (tick m d) := by
  by_cases h : d=0 ∨ m.p=0
  · exact (q.pop d h).weak
  obtain ⟨t,l,b,p⟩ := m
  cases d <;> cases p <;> simp at h
  rename_i d k
  rw [ax]
  refine ⟨rfl,?_⟩
  have z := weak_first b d k
  cases eq : gen b d k with
  | nil =>
    have len := genlen b d k
    rw [eq,List.length_nil] at len
    have := count_pos k
    omega
  | cons a v => rw [eq] at z;exact z

theorem trivial_tick {m : M} (t : m.t=0) {d : Nat} (h : d < 2) :
    (tick m d).t = 0 := by
  obtain ⟨t',l,b,p⟩ := m
  change t'=0 at t
  subst t'
  rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
  · simp
  · cases p <;> simp [feed]

theorem Weak.tick4 {m : M} (q : Weak m) {d : Nat} (h : d < 5) :
    (tick m d).t = 0 := by
  obtain ⟨t,l,b,p⟩ := m
  obtain ⟨eq,g⟩ := q
  change t=0 at eq
  subst t
  cases d with
  | zero => simp
  | succ d =>
    cases p with
    | zero =>
      rw [mode]
      dsimp
      split
      · exact g d (by omega) (by assumption)
      · rfl
    | succ k => rw [ax];rfl

theorem Weak.tiny {m x w r} (q : Weak m) (e : Ends m x w r) (lim : x < 5) :
    (exec m w).t=0 := by
  have a := q.tick4 (d:=read x) (by have := shrink x;omega)
  have l : tail x < 2 := tail_cap lim
  have b := trivial_tick a (d:=read (tail x)) (by have := shrink (tail x);omega)
  cases e with
  | last => exact a
  | more _ e =>
    rw [exec]
    cases e with
    | last => exact b
    | more _ e =>
      rw [exec,(e.zero (by have := half (tail x);omega)).1,b]

theorem Silent.tiny {m x w r} (q : Silent m) (p : m.p=0) (e : Ends m x w r) (lim : x<128) :
    (exec m w).t=0 := by
  have a := q.pop (read x) (.inr p)
  have l : tail x < 15 := tail_cap (by change x <135;omega)
  have b := a.nextWeak (read (tail x))
  cases e with
  | last => exact a.1
  | more _ e =>
    rw [exec]
    cases e with
    | last => exact b.1
    | more _ e =>
      rw [exec]
      exact b.tiny e (tail_cap (by change tail x <20;omega))

#print axioms Silent.tiny
#print axioms Silent.bound
end RankField

