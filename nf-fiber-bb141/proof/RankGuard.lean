import RankLock
namespace RankField
open CountUp (pair fields right_le)
open FixedFields (tail half)
open Ranked133 (M gen seed feed low_tail shift_pair budget budget_square)
set_option maxHeartbeats 2500000

def Guard (x : Nat) : Prop := 128 ≤ x ∧ ∀ {d m w r}, 0 < d → d ≤ x →
    Silent m → m.p=0 → Ends m (x-d) w r →
    (exec m w).t = 0 ∨ 4*(1+(exec m w).t) ≤ d

theorem base_guard : Guard 128 := by
  refine ⟨Nat.le_refl _,?_⟩
  intro d m w r hd _ g p e
  exact Or.inl (g.tiny p e (by omega))

theorem Guard.extend {y f : Nat} (g : Guard y) (hf : f ≤ y) : Guard (pair f y) := by
  refine ⟨Nat.le_trans g.1 (right_le _ _),?_⟩
  intro d m w r hd _ safe p e
  by_cases le : d ≤ y
  · rw [shift_pair _ _ _ le] at e
    have a := safe.pop (f+d) (.inr p)
    cases e with
    | last =>
      rw [read_pair,exec,exec]
      exact Or.inl a.1
    | more _ q =>
      rw [read_pair,tail_pair] at q
      rw [read_pair,exec]
      apply g.2 hd le a _ q
      obtain ⟨t,l,h,b⟩ := m
      change b=0 at p
      subst b
      rw [show f+d = f+d-1+1 by omega,mode]
  · have sy := g.1
    have b := safe.bound p e
    have z := low_tail hf (Nat.lt_of_not_ge le)
    have sq := budget_square (pair f y-d)
    have bz : tail (tail (pair f y-d)) ≤ budget (pair f y-d) := Nat.le_add_left _ _
    right
    by_cases hh : 28 ≤ budget (pair f y-d)
    · have := Nat.mul_le_mul_right (budget (pair f y-d)) hh
      omega
    · omega

theorem spacious (f y : Nat) : 2*y ≤ pair f y := by
  have h := half (pair f y)
  rwa [tail_pair] at h

theorem padding (n : Nat) : ∃ z, Guard z ∧ n ≤ z := by
  induction n with
  | zero => exact ⟨_,base_guard,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨x,g,h⟩ := ih
    have a := g.1
    have t := spacious 0 x
    exact ⟨_,Guard.extend g (Nat.zero_le _),by omega⟩

theorem padded (u : Script) (n : Nat) :
    ∃ z, Guard (fields u z) ∧ n ≤ fields u z ∧ 128 ≤ z := by
  induction u generalizing n with
  | nil =>
    obtain ⟨z,g,h⟩ := padding n
    exact ⟨z,g,h,g.1⟩
  | cons c u ih =>
    obtain ⟨z,g,h,l⟩ := ih (n+c)
    have e := Guard.extend g (f:=c) (by omega)
    have hi := right_le c (fields u z)
    exact ⟨z,e,by rw [fields];omega,l⟩

def target (k : Nat) := pair (k+3) k

theorem gradual {k d p : Nat} {w r} (g : Guard k) (h : 0 < d)
    (le : d ≤ k) (e : Ends (seed (p+1)) (target k-d) w r) :
    (exec (seed (p+1)) w).t = 0 ∨ 4*(1+(exec (seed (p+1)) w).t) ≤ d := by
  rw [target,shift_pair _ _ _ le,show k+3+d=k+2+d+1 by omega] at e
  obtain ⟨v,rfl,q⟩ := e.peel rfl
  rw [exec]
  apply g.2 h le (silent_load (by omega) _) _ q
  rw [seed,ax];rfl

theorem frontAt {u : Script} {m : M} {z w r} (p : Ends m (fields u z) w r)
    (len : u.length ≤ m.s.length) : ∃ v, w = u ++ v := by
  induction u generalizing w m with
  | nil => exact ⟨_,rfl⟩
  | cons c u ih =>
    rw [fields] at p
    rw [List.length_cons] at len
    have ne : m.s ≠ [] := by intro e; rw [e,List.length_nil] at len;omega
    obtain ⟨v,rfl,q⟩ := p.peel (noempty ne _)
    obtain ⟨v',rfl⟩ := ih q (by have := loss m c;omega)
    exact ⟨_,rfl⟩

theorem bigAt (u : Script) {z : Nat} (h : 1 ≤ z) : u.length+z ≤ fields u z := by
  induction u with
  | nil => simp [fields]
  | cons c u ih =>
    rw [fields,List.length_cons]
    have := spacious c (fields u z)
    omega

theorem deliver {k p z : Nat} {w r} {u : Script} (h : k = fields u z) (hz : 128 ≤ z)
    (cap : k ≤ p+1) (e : Ends (seed (p+1)) (target k) w r)
    (hit : ∀ m : M, 3 ≤ m.h → m.p=0 → m.s ≠ [] → Hit m u) :
    Hit (seed (p+1)) w := by
  obtain ⟨v,rfl,q⟩ := e.peel rfl
  rw [hit_cons]
  right
  have ht := bigAt u (z:=z) (by omega)
  have len : k+1 ≤ (tick (seed (p+1)) (k+3)).s.length := by
    rw [seed,ax]
    simp only [feed,List.length_tail,List.length_append,genlen,List.length_cons]
    have := count_pos p;omega
  have high : 3 ≤ (tick (seed (p+1)) (k+3)).h := by
    rw [seed,ax]
    have b := gen_high 0 (k+2) p
    cases f : gen 0 (k+2) p with
    | nil =>
      have l := genlen 0 (k+2) p
      rw [f,List.length_nil] at l
      have := count_pos p
      omega
    | cons y ys =>
      rw [f] at b
      exact b _ List.mem_cons_self
  obtain ⟨a,b,f,g⟩ := hit _ high (by rw [seed,ax];rfl)
    (fun z => by rw [z,List.length_nil] at len;omega)
  have eq : Ends (tick (seed (p+1)) (k+3)) (fields u z) v r := h ▸ q
  obtain ⟨l,rfl⟩ := frontAt eq (by omega)
  exact ⟨a,b++l,by simp [f],g⟩

#print axioms deliver
#print axioms gradual
end RankField

