import Dispatch
import Count
import Seed

namespace Micro
open Port133 (State advance walk arrives)
open Wall (program Hit)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def proj (s : State) : Wall.State := (6,toRegs (mem s))

theorem project (s : State) (ha : arrives s) : Hit program (proj s) := by
  obtain ⟨j,hj⟩ := ha
  induction j generalizing s with
  | zero => contradiction
  | succ j ih =>
    have d := dispatch s
    by_cases f : (advance s).1 = true
    · rw [ite_eq_left f] at d
      obtain ⟨m,e⟩ := d
      exact e.iff_hit.mpr ⟨0,rfl⟩
    · rw [ite_eq_right f] at d
      simp only [walk,f,Bool.false_or] at hj
      exact d.iff_hit.mpr (ih (advance s).2 hj)

theorem reflect (s : State) (ha : Hit program (proj s)) : arrives s := by
  obtain ⟨n,hn⟩ := ha
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases f : (advance s).1 = true
    · exact ⟨1,by simp only [walk,f,Bool.true_or]⟩
    · have d := dispatch s
      rw [ite_eq_right f] at d
      obtain ⟨k,hk,ev,early⟩ := d.count
      have le : k ≤ n := Nat.le_of_not_lt fun e => early n e hn
      unfold proj at hn
      rw [← Nat.add_sub_of_le le,walk_add,ev] at hn
      obtain ⟨j,hj⟩ := ih (n-k) (by omega) (advance s).2 hn
      exact ⟨j+1,by simp only [walk,hj,Bool.or_true]⟩

theorem agrees (s : State) : Hit program (proj s) ↔ arrives s :=
  ⟨reflect s,project s⟩

#print axioms project
#print axioms reflect
#print axioms agrees
end Micro
