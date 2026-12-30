import RankReset
import RankObserve
import RankPort
import Batch

namespace Micro.RankBridge
open Loc
open CountUp (pair unpair unpair_pair E F inst)
open Port133 (pop Reg State finish execute)
open RankPort (advance issue)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def mem (s : State) : Mem := ⟨0,s.r.h,0,s.r.l,s.w,s.r.p,0,s.r.t⟩

def Arrive (a : Nat) (m : Mem) (x : Bool × Reg × Nat) : Prop :=
  if x.1 then ∃ n : Mem, Steps ops a m 2051 n
  else Steps ops a m 0 (mem ⟨x.2.1,x.2.2⟩)

theorem Arrive.before {a b : Nat} {m n : Mem} {x} (e : Steps ops a m b n)
    (h : Arrive b n x) : Arrive a m x := by
  unfold Arrive at *
  split <;> rename_i he <;> simp only [he,ite_true] at h
  · obtain ⟨l,f⟩ := h
    exact ⟨l,e.trans f⟩
  · exact e.trans h

theorem gate (c s w r t : Nat) :
    Arrive 1982 ⟨0,c,0,s,w,r,0,t⟩
      (decide (c=2),{pop t s with p:=r+RankField.gain c},w) := by
  by_cases h : c=2
  · simp only [Arrive,decide_eq_true_eq,h,ite_true]
    exact detect 2 s w r t rfl
  · simp only [Arrive,decide_eq_true_eq,h,ite_false]
    exact observe c s w r t h

theorem mode (c : Nat) (v : F) :
    Arrive 1942 (Buf 0 c v) (false,pop (if c=E v.t v.p then v.p else 0) v.l,v.w) :=
  Arrive.before (toMODE c v).thaw (gate 0 _ _ 0 _)

theorem enterAX (c k : Nat) (v : F) :
    Arrive 1996 (Buf k c v)
      (let a := execute c (Port133.header c v) k
       (false,pop (if c+k+1=E a.t a.p then a.p else 0) a.l,a.w)) :=
  Arrive.before ((header k c v).trans (blocks c k (Port133.header c v))).thaw
    (mode _ _)

private theorem man_issue (t s c r w y : Nat) (h : unpair w=(0,y)) :
    issue ⟨t,s,c,r⟩ w = (decide (c=2),{pop t s with p:=r+RankField.gain c},y) := by
  simp only [issue,RankPort.expand,RankField.read,FixedFields.tail,h,RankField.legacy,
    Ranked133.put,Port133.issue,unpair_pair,Nat.zero_add]

private theorem mode_issue (t s c w d y : Nat) (h : unpair w=(d+1,y)) :
    issue ⟨t,s,c,0⟩ w = (false,pop (if c=E t d then d else 0) s,y) := by
  simp only [issue,RankPort.expand,RankField.read,FixedFields.tail,h,RankField.legacy,
    Ranked133.put,Port133.issue,unpair_pair,Nat.zero_add]

private theorem ax_issue (t s c k w d y : Nat) (h : unpair w=(d+1,y)) :
    issue ⟨t,s,c,k+1⟩ w =
      (let a := execute c (Port133.header c ⟨t,s,d,y⟩) k
       (false,pop (if c+k+1=E a.t a.p then a.p else 0) a.l,a.w)) := by
  simp only [issue,RankPort.expand,RankField.read,FixedFields.tail,h,RankField.legacy,
    Ranked133.put,Port133.issue,unpair_pair,Nat.zero_add,finish,pop]

/-- Enter directly at the header after decoding a positive field at positive rank. -/
theorem direct (t s c k w d y : Nat) (h : unpair w=(d+1,y)) :
    Arrive 1996 ⟨d,c,0,s,y,k,0,t⟩ (issue ⟨t,s,c,k+1⟩ w) := by
  rw [ax_issue t s c k w d y h]
  exact enterAX c k ⟨t,s,d,y⟩

theorem fetch (s : State) :
    Arrive 16 (mem s) (issue s.r s.w) := by
  have field : Field ops 16 B 26 := by decide +kernel
  have f : ops 26 = .dn B 27 1982 := by rfl
  have g : ops 27 = .dn R 1996 1942 := by rfl
  rcases s with ⟨⟨t,l,c,r⟩,w⟩
  apply Arrive.before (field.runB r c ⟨t,l,0,w⟩)
  cases h : unpair w with
  | mk x y =>
    simp only [inst,Buf,h,Nat.zero_add]
    cases x with
    | zero =>
      rw [man_issue t l c r w y h]
      exact Arrive.before (.no f rfl) (gate c l y r t)
    | succ d =>
      apply Arrive.before (.yes f (k:=d) rfl)
      cases r with
      | zero =>
        rw [mode_issue t l c w d y h]
        exact Arrive.before (.no g rfl) (mode c ⟨t,l,d,y⟩)
      | succ k =>
        exact Arrive.before (.yes g (k:=k) rfl) (direct t l c k w d y h)

theorem close (a : Nat) (m : Mem) (s : State) (f : Arrive a m (issue s.r s.w)) :
    if (advance s).1 then ∃ n : Mem, Steps ops a m 2051 n
    else Steps ops a m 16 (mem (advance s).2) := by
  unfold Arrive at f
  change if (issue s.r s.w).1 then ∃ n : Mem, Steps ops a m 2051 n
    else Steps ops a m 16 (mem
      (if (issue s.r s.w).2.1.l = 0 then
        ⟨⟨0,pair ((issue s.r s.w).2.1.h + 1 + (issue s.r s.w).2.1.t) 0,
          0,(issue s.r s.w).2.1.p⟩,(issue s.r s.w).2.1.h + (issue s.r s.w).2.2⟩
       else ⟨(issue s.r s.w).2.1,(issue s.r s.w).2.2⟩))
  cases e : issue s.r s.w with
  | mk b x =>
    rcases x with ⟨⟨t,l,c,r⟩,w⟩
    rw [e] at f
    dsimp only at f ⊢
    split
    · rename_i hb
      rwa [ite_eq_left hb] at f
    · rename_i hb
      rw [ite_eq_right hb] at f
      by_cases hl : l=0
      · subst l
        rw [ite_eq_left rfl]
        exact f.trans (reset c w r t)
      · rw [ite_eq_right hl]
        exact f.trans (restore c l w r t hl)

theorem dispatch (s : State) :
    if (advance s).1 then ∃ m : Mem, Steps ops 16 (mem s) 2051 m
    else Steps ops 16 (mem s) 16 (mem (advance s).2) :=
  close 16 (mem s) s (fetch s)

#print axioms fetch
#print axioms dispatch
end Micro.RankBridge
