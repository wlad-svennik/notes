import Commands

namespace Micro
open Loc
open CountUp (pair unpair unpair_pair left_le)
open Port133 (State Reg issue advance)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem dispatch (s : State) :
    if (advance s).1 then ∃ m : Mem, Steps ops 6 (mem s) @@PC0@@ m
    else Steps ops 6 (mem s) 6 (mem (advance s).2) := by
  have f := fetch s
  unfold Arrive at f
  unfold advance
  dsimp only
  split
  · rename_i h
    rwa [ite_eq_left h] at f
  · rename_i h
    rw [ite_eq_right h] at f
    cases e : issue s.r s.w with
    | mk b x =>
      rcases x with ⟨⟨t,l,c,p⟩,w⟩
      rw [e] at f
      dsimp only at f ⊢
      by_cases hl : l=0
      · subst l
        rw [ite_eq_left rfl]
        exact f.trans (reset133 p c w t)
      · rw [ite_eq_right hl]
        exact f.trans (restore133 p c l w t hl)

#print axioms dispatch
end Micro
