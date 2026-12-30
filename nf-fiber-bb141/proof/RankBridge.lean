import RankDispatch
import Count
import RankReady

namespace Micro.RankBridge
open Port133 (State)
open RankPort (advance walk arrives)
open Wall (program Hit)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def proj (s : State) : Wall.State := (16,toRegs (mem s))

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

/-- The blank-tape computation reaches the header, with the rank test complete.
The hypothetical first field of the opening state has exactly this effect. -/
theorem opening_steps :
    Steps ops 1996 ⟨1,0,0,10,0,3,0,8⟩ 16 (mem RankPort.first) := by
  have f := direct 8 10 0 3 (CountUp.pair 2 0) 1 0 (CountUp.unpair_pair 2 0)
  have e := close 1996 ⟨1,0,0,10,0,3,0,8⟩ RankPort.opening f
  rw [RankPort.opened] at e
  exact e

theorem start_hit :
    Hit program (1996,toRegs ⟨1,0,0,10,0,3,0,8⟩) ↔ arrives RankPort.first :=
  opening_steps.iff_hit.trans (agrees RankPort.first)

#print axioms project
#print axioms reflect
#print axioms agrees
#print axioms opening_steps
#print axioms start_hit
end Micro.RankBridge
