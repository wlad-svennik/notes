import RankPlay

namespace RankPort
open Port133 (State Reg)
open RankField (read legacy tick stop Hit flag hit_cons exec)
open FixedFields (tail)

def expand (m : Reg) (w : Nat) := Ranked133.put (legacy m.p m.h (read w)) (tail w)
def issue (m : Reg) (w : Nat) := Port133.issue {m with p:=0} (expand m w)
def advance (s : State) := Port133.advance ⟨{s.r with p:=0}, expand s.r s.w⟩
def walk (s : State) : Nat → Bool × State
  | 0 => (false,s)
  | k+1 =>
    let a := advance s
    let b := walk a.2 k
    (a.1 || b.1,b.2)
def arrives (s : State) : Prop := ∃ k, (walk s k).1 = true

theorem join133 (s : State) (j k : Nat) :
    walk s (j+k) =
    let a := walk s j
    let b := walk a.2 k
    (a.1 || b.1, b.2) := by
  induction j generalizing s with
  | zero => simp [walk]
  | succ j ih => rw [Nat.succ_add,walk,ih,walk];simp only [Bool.or_assoc]

theorem later133 (s : State) (i j : Nat) (p : (walk (walk s i).2 j).1=true) :
    arrives s := by
  refine ⟨i+j,?_⟩
  rw [join133]
  simp only [p,Bool.or_true]

theorem safePrefix {P : Prop} (s : State) (t : Nat)
    (sat : (walk s t).1 = true → P)
    (aligned : arrives (walk s t).2 ↔ P) : arrives s ↔ P := by
  constructor
  · rintro ⟨k,hk⟩
    have hm : (walk s (t+k)).1=true := by
      rw [Nat.add_comm,join133]
      simp only [hk,Bool.true_or]
    simp only [join133,Bool.or_eq_true] at hm
    exact hm.elim sat (fun q => aligned.mp ⟨k,q⟩)
  · intro p
    obtain ⟨k,hk⟩ := aligned.mpr p
    exact later133 s t k hk

theorem chain {P : Prop} (s : Nat → State) (d : Nat → Nat) (b : Nat)
    (pos : ∀ i, b ≤ i → 0 < d i)
    (go : ∀ i, b ≤ i → (walk (s i) (d i)).2 = s (i+1))
    (correct : ∀ i, b ≤ i → (walk (s i) (d i)).1 = true → P)
    (cover : P → ∃ i, b ≤ i ∧ (walk (s i) (d i)).1 = true) : arrives (s b) ↔ P := by
  constructor
  · rintro ⟨k,hk⟩
    suffices ∀ i k, b ≤ i → (walk (s i) k).1=true → P from this b k (Nat.le_refl _) hk
    intro i k
    induction k using Nat.strongRecOn generalizing i with
    | ind k ih =>
      intro hi e
      have big : (walk (s i) (d i + (k-d i))).1=true := by
        rw [show d i + (k-d i) = k+(d i-k) by omega,join133]
        simp only [e,Bool.true_or]
      simp only [join133,go i hi,Bool.or_eq_true] at big
      refine big.elim (correct i hi) (fun u => ?_)
      have kpos : 0<k := by
        cases k with
        | zero => contradiction
        | succ _ => omega
      have dp := pos i hi
      exact ih (k-d i) (by omega) (i+1) (by omega) u
  · intro h
    obtain ⟨i,hi,hg⟩ := cover h
    have descend (n : Nat) : arrives (s (b+n)) → arrives (s b) := by
      induction n with
      | zero => exact id
      | succ n ih =>
        rintro ⟨k,e⟩
        apply ih
        apply later133 (s (b+n)) (d (b+n)) k
        rw [go _ (by omega)]
        exact e
    apply descend (i-b)
    rw [Nat.add_sub_of_le hi]
    exact ⟨_,hg⟩
#print axioms chain
#print axioms safePrefix

open CountUp (stack)
open Ranked133 (M Cmd seed carry regs pack live)

theorem issue_pack (m : M) (w : Nat) :
    Port133.issue {pack m with p:=0} (expand (pack m) w) =
      (flag m (read w),pack (tick m (read w)),tail w) := by
  have e := Ranked133.issue_put {m with p:=0} (legacy m.p m.h (read w)) (tail w)
  have f (c : Cmd) : Ranked133.flag {m with p:=0} c = Ranked133.flag m c := by cases c <;> rfl
  rw [f] at e
  exact e

theorem transported (n : Nat) (m : M) (d : Nat) :
    if stop m d then
      let r := pack (tick (carry n m) d)
      r.l=0 ∧ r.h=n+1 ∧ r.p=(tick m d).p ∧ r.t=(tick m d).t
    else tick (carry n m) d = carry n (tick m d) := by
  have e := Ranked133.transported n {m with p:=0} (legacy m.p m.h d)
  have f (c : Cmd) : Ranked133.stop {m with p:=0} c = Ranked133.stop m c := by cases c <;> rfl
  rw [f] at e
  exact e

theorem walking {m : M} {x w r} (p : RankField.Ends m x w r) (n : Nat) :
    let a := walk ⟨regs n m,x⟩ w.length
    (a.1=true ↔ Hit m w) ∧ a.2 = ⟨regs (n+1+(exec m w).t) (seed (exec m w).p),n+1+r⟩ := by
  have fl (m : M) (c : Nat) : flag (carry n m) c = flag m c := by
    have q (a : Cmd) : Ranked133.flag (carry n m) a = Ranked133.flag m a := by cases a <;> rfl
    exact q _
  induction p with
  | @last m x h =>
    have e := transported n m (read x)
    simp only [h,ite_true] at e
    simp only [List.length_cons,List.length_nil,walk,advance,Port133.advance,regs,issue_pack,fl,e.1,e.2.1,e.2.2.1,e.2.2.2,ite_true,
      Bool.or_false,hit_cons]
    simp [Hit,pack,carry,seed,stack,exec,Nat.add_right_comm (n+1) 1]
  | @more m x w r h p ih =>
    have e := transported n m (read x)
    simp only [h,Bool.false_eq_true,ite_false] at e
    have a := live n (tick m (read x))
    unfold regs at a ih
    simp only [List.length_cons,walk,advance,Port133.advance,regs,issue_pack,fl,e,a,ite_false,hit_cons,Bool.or_eq_true,exec,ih.1,ih.2,and_self]

#print axioms walking
end RankPort

