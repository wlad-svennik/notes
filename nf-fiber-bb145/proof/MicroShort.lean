import Count
import Seed

namespace Micro
open Wall (program walk ShortPath)

private theorem once7 {p : Nat} {m : Mem} {t : Wall.State}
    (h : ops7 p ≠ .halt) (dest : execOp (ops7 p) m = t) :
    ShortPath (p,toRegs m) t := by
  obtain ⟨eq,sel⟩ := selected h
  have live : ops p ≠ .halt := by rw [eq]; exact h
  refine ⟨1, ?_, ?_⟩
  · change Wall.next program (p,toRegs m) = t
    rw [next_eq m live,eq,dest]
  · intro i hi
    have z : i = 0 := by omega
    subst i
    exact ⟨Nat.ne_of_lt (nonhalt live),sel⟩

theorem Steps.short {p q : Nat} {m n : Mem} (e : Steps ops7 p m q n) :
    ShortPath (p,toRegs m) (q,toRegs n) := by
  induction e with
  | tick h =>
    apply once7 (by rw [h]; exact Op.noConfusion)
    rw [h]
    rfl
  | yes h v =>
    apply once7 (by rw [h]; exact Op.noConfusion)
    simp [h,execOp,v]
  | @no p j q z m h v =>
    apply once7 (by rw [h]; exact Op.noConfusion)
    have same := put_same m j
    rw [v] at same
    simp [h,execOp,v,same]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨k,ek,lk⟩ := ih₁
    obtain ⟨l,el,ll⟩ := ih₂
    refine ⟨k+l, by rw [walk_add,ek,el], ?_⟩
    intro j hj
    by_cases short : j < k
    · exact lk j short
    · rw [← Nat.add_sub_of_le (Nat.le_of_not_lt short), walk_add, ek]
      exact ll (j-k) (by omega)

#print axioms Steps.short
end Micro
