import Batch
import Observe
import Reset

namespace Micro
open Loc
open CountUp (pair unpair unpair_pair E F inst)
open Port133 (pop issue Reg State advance finish execute)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def mem (s : State) : Mem := ⟨s.r.p,s.r.h,0,s.r.l,s.w,0,0,s.r.t⟩

def Arrive (a : Nat) (m : Mem) (x : Bool × Reg × Nat) : Prop :=
  if x.1 then ∃ n : Mem, Steps ops a m @@PC0@@ n
  else Steps ops a m 0 (mem ⟨x.2.1,x.2.2⟩)

theorem Arrive.before {a b : Nat} {m n : Mem} {x} (e : Steps ops a m b n)
    (h : Arrive b n x) : Arrive a m x := by
  unfold Arrive at *
  split <;> rename_i he <;> simp only [he,ite_true] at h
  · obtain ⟨l,f⟩ := h
    exact ⟨l,e.trans f⟩
  · exact e.trans h

theorem gate (b c s w t : Nat) :
    Arrive @@PC69@@ ⟨b,c,0,s,w,0,0,t⟩ (decide (c=2),{pop t s with p:=b},w) := by
  by_cases h : c=2
  · simp only [Arrive,decide_eq_true_eq,h,ite_true]
    obtain ⟨m,h⟩ := detect133 b 2 s w t rfl
    exact ⟨m,h.thaw⟩
  · simp only [Arrive,decide_eq_true_eq,h,ite_false]
    exact (observe133 b c s w t h).thaw

theorem mode (c : Nat) (v : F) :
    Arrive @@PC109@@ (Buf 0 c v) (false,pop (if c=E v.t v.p then v.p else 0) v.l,v.w) :=
  Arrive.before (toMODE c v).thaw (gate 0 0 _ _ _)

theorem fetch (s : State) :
    Arrive 6 (mem s) (issue s.r s.w) := by
  have a : Field ops 6 R 16 := by decide +kernel
  have d : Field ops 16 B 26 := by decide +kernel
  have f : ops 26 = .dn R 27 @@PC69@@ := by rfl
  rcases s with ⟨⟨t,l,c,b⟩,w⟩
  have e := a.runR b c l w t
  apply Arrive.before e
  apply Arrive.before (d.runB (unpair w).1 c ⟨t,l,b,(unpair w).2⟩)
  cases h : unpair w with
  | mk i v =>
    cases g : unpair v with
    | mk z r =>
      simp only [issue,h,g,inst,Buf]
      match i with
      | 0 => exact Arrive.before (.no f rfl) (gate _ _ _ _ _)
      | 1 => exact Arrive.before (.trans (.yes f (k:=0) rfl) (.no (show ops 27 = .dn R @@PC55@@ @@PC109@@ by rfl) rfl))
                         (mode c ⟨t,l,b+z,r⟩)
      | k+2 =>
        exact Arrive.before (.trans (.yes f (k:=k+1) rfl) (ax c k ⟨t,l,b+z,r⟩).thaw)
                         (mode _ _)

#print axioms gate
#print axioms mode
#print axioms fetch
end Micro
