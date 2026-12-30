import RankSweep
namespace RankField
open CountUp (pair unpair unpair_pair pair_unpair rest_le)
open FixedFields (half tail)
open Ranked133 (M feed seed gen)
set_option maxHeartbeats 2500000

def read (x : Nat) := (unpair x).1
@[simp] theorem read_pair (a b : Nat) : read (pair a b) = a := by simp only [read,unpair_pair]
@[simp] theorem tail_pair (a b : Nat) : tail (pair a b) = b := by simp only [tail,unpair_pair]

theorem shorter {x : Nat} (h : x ≠ 0) : tail x < x := by
  have := half x
  omega

theorem shrink (x : Nat) : read x + tail x ≤ x := by
  have e := pair_unpair x
  have h := FixedFields.tri ((unpair x).1+(unpair x).2)
  unfold pair at e
  unfold read tail
  omega

inductive Ends : M → Nat → Script → Nat → Prop
 | last {m : M} {x : Nat} (h : stop m (read x) = true) :
    Ends m x [read x] (tail x)
 | more {m : M} {x : Nat} {w : Script} {r : Nat} (h : stop m (read x) = false)
      (p : Ends (tick m (read x)) (tail x) w r) :
    Ends m x (read x::w) r

def play (m : M) (x : Nat) : Script × Nat :=
 if h : x=0 then (List.replicate (m.s.length+1) 0,0)
 else if stop m (read x) then ([read x],tail x)
 else
   let v := play (tick m (read x)) (tail x)
   (read x::v.1,v.2)
termination_by x
decreasing_by exact shorter h

theorem idle (m : M) :
    Ends m 0 (List.replicate (m.s.length+1) 0) 0 := by
  obtain ⟨t,s,h,p⟩ := m
  induction s generalizing t h p with
  | nil => exact Ends.last (x:=0) (m:=⟨t,[],h,p⟩) rfl
  | cons x l ih =>
    rw [List.replicate_succ]
    apply Ends.more (x:=0) (m:=⟨t,x::l,h,p⟩) (by rfl)
    change Ends (tick _ 0) 0 _ 0
    rw [man]
    exact ih t x _

theorem valid (m : M) (x : Nat) : Ends m x (play m x).1 (play m x).2 := by
  induction x using Nat.strongRecOn generalizing m with
  | ind x ih =>
    rw [play]
    split
    · subst x; exact idle m
    · rename_i hx
      split
      · rename_i hs; exact Ends.last hs
      · rename_i hs
        exact Ends.more (Bool.eq_false_iff.mpr hs) (ih _ (shorter hx) _)

namespace Ends
variable {m : M} {x : Nat} {w : Script} {r : Nat}

theorem residue (p : Ends m x w r) : r ≤ tail x := by
  induction p with
  | last => exact Nat.le_refl _
  | more _ _ ih => exact Nat.le_trans ih (rest_le _)

theorem safe (p : Ends m x w r) (h : x ≤ m.s.length) : r=0 := by
  induction p with
  | @last m x e =>
    by_cases hx : x=0
    · subst x; rfl
    have n : m.s ≠ [] := by intro a;rw [a] at h;simp at h;omega
    rw [noempty n] at e
    contradiction
  | @more m x w r e p ih =>
    by_cases hx : x=0
    · have l : r ≤ tail x := Nat.le_trans p.residue (rest_le _)
      have := half x
      omega
    apply ih
    have := loss m (read x)
    have := shorter hx
    omega

theorem peel {a b : Nat} (p : Ends m (pair a b) w r)
    (h : stop m a = false) :
    ∃ u, w = a::u ∧ Ends (tick m a) b u r := by
  cases p with
  | last g => rw [read_pair,h] at g; contradiction
  | more _ q => simp only [read_pair,tail_pair] at q ⊢; exact ⟨_,rfl,q⟩

theorem bound (p : Ends m x w r) : (exec m w).t ≤ m.t+x := by
  induction p with
  | @last m x h =>
    rw [exec,exec]
    have := cost m (read x)
    have := shrink x
    omega
  | @more m x w r h p ih =>
    rw [exec]
    have := cost m (read x)
    have := shrink x
    omega

theorem zero (p : Ends m x w r) (h : x=0) :
    (exec m w).t = m.t ∧ (exec m w).p = m.p + cash (m.h::m.s) := by
  induction p with
  | @last m x h =>
    subst x
    obtain ⟨t,l,y,p⟩ := m
    have e : l.isEmpty = true := h
    have eq : l=[] := List.isEmpty_iff.mp e
    subst l
    change (exec _ [0]).t = _ ∧ (exec _ [0]).p = _
    simp [exec]
  | @more m x w r h p ih =>
    subst x
    rw [exec]
    obtain ⟨e,f⟩ := ih rfl
    rw [e,f]
    obtain ⟨t,l,y,b⟩ := m
    have e : l.isEmpty = false := h
    cases l with
    | nil => contradiction
    | cons z l =>
      simp only [show read 0 = 0 from rfl,man,List.tail_cons,List.headD_cons,cash_cons]
      simp [Nat.add_assoc]

end Ends

def capacity (m : M) := cash (m.h::m.s)

theorem cap_feed (t : Nat) (l : List Nat) : capacity (feed t l) = cash l := by
  cases l <;> rfl

theorem gain_le (x : Nat) : gain x ≤ 1 := by unfold gain;split <;> omega

theorem cap_loss (m : M) (d : Nat) : capacity m ≤ capacity (tick m d) + 1 := by
  obtain ⟨t,l,h,p⟩ := m
  have a : capacity ⟨t,l,h,p⟩ ≤ cash l + 1 := by
    change cash (h::l) ≤ _
    rw [cash_cons];have := gain_le h;omega
  have b (t' : Nat) : capacity ⟨t',l.tail,l.headD 0,p+gain h⟩ = cash l := cap_feed t' l
  cases d with
  | zero => rw [man,b];exact a
  | succ d =>
    cases p with
    | zero =>
      rw [mode]
      change _ ≤ capacity (feed _ l) + 1
      rw [cap_feed]; exact a
    | succ k =>
      rw [ax,cap_feed,cash_append,cash_cons,cash_cons];omega

theorem Ends.accumulate {m x w r} (p : Ends m x w r) :
    capacity m ≤ (exec m w).p + x := by
  induction p with
  | @last m x h =>
    by_cases hx : x=0
    · rw [(Ends.last h).zero hx |>.2]
      unfold capacity; omega
    have emp : m.s = [] := by
      by_cases e : m.s = []
      · exact e
      rw [noempty e] at h
      contradiction
    rw [capacity,emp,cash_cons,cash_nil]
    have := gain_le m.h;omega
  | @more m x w r h p ih =>
    by_cases hx : x=0
    · rw [(Ends.more h p).zero hx |>.2]
      unfold capacity;omega
    rw [exec]
    have := shorter hx
    have := cap_loss m (read x)
    omega

theorem Ends.seed_ax {k x w r d} (p : Ends (seed (k+1)) (pair (d+1) x) w r)
    (limit : x ≤ k+1) :
    r=0 ∧ (exec (seed (k+1)) w).t ≤ x ∧ 4*(k+1) ≤ (exec (seed (k+1)) w).p := by
  obtain ⟨v,rfl,q⟩ := p.peel rfl
  rw [exec,seed,ax]
  rw [seed,ax] at q
  have a := count_pos k
  have t := q.bound
  have f := q.accumulate
  rw [cap_feed,cash_append,cash_gen] at f
  refine ⟨q.safe ?_,?_,by omega⟩
  · simp only [feed,List.length_tail,List.length_append,genlen,List.length_cons]
    omega
  · simpa only [feed,Nat.zero_add] using t

theorem Ends.seed_man {p x w r} (h : Ends (seed p) (pair 0 x) w r) :
    r=x ∧ (exec (seed p) w).t = 0 ∧ (exec (seed p) w).p=p := by
  cases h with
  | last =>
    rw [read_pair,tail_pair]
    simp [exec,seed,show gain 0=0 from rfl]
  | more a =>
    rw [read_pair] at a
    cases a

#print axioms Ends.seed_ax
end RankField

