import Ops
import Trace

namespace Micro

theorem walk_add (a b : Nat) (s : Wall.State) :
    Wall.walk Wall.program (a+b) s =
      Wall.walk Wall.program b (Wall.walk Wall.program a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (Wall.next Wall.program s)

-- Interpret a single arithmetic instruction at the register boundary.
def execOp (op : Op) (m : Mem) : Wall.State :=
  match op with
  | .up j y => (y, toRegs (put m j (get m j + 1)))
  | .dn j y z => (if get m j = 0 then z else y, toRegs (put m j (get m j - 1)))
  | .halt => (Wall.program.halt, toRegs m)

private theorem validPc {p : Nat} (h : ops p ≠ .halt) : p < @@PC0@@ := by
  by_cases hp : p < @@PC0@@
  · exact hp
  · exact (h (by simp [ops,hp])).elim

theorem next_eq {p : Nat} (m : Mem) (h : ops p ≠ .halt) :
    Wall.next Wall.program (p,toRegs m) = execOp (ops p) m := by
  rw [ops, ite_eq_left (validPc h)]
  let d := Wall.read p
  change (d.dst (Unary.works d.b (get m (loc d.j))), Wall.upd (toRegs m) d.j d.b) =
    execOp (if d.b then .up (loc d.j) d.yes else .dn (loc d.j) d.yes d.no) m
  rw [← put_upd]
  cases hb : d.b <;> simp [Wall.Node.dst, Unary.works, Unary.after, execOp]

private def Segment (s t : Wall.State) : Prop :=
  ∃ k : Nat, 0 < k ∧ Wall.walk Wall.program k s = t ∧
    ∀ j, j < k → (Wall.walk Wall.program j s).1 ≠ Wall.program.halt

private theorem once {p : Nat} {m : Mem} {t : Wall.State}
    (h : ops p ≠ .halt) (dest : execOp (ops p) m = t) : Segment (p,toRegs m) t := by
  refine ⟨1, Nat.zero_lt_one, (next_eq m h).trans dest, ?_⟩
  intro j hj
  have hz : j = 0 := by omega
  subst j
  exact Nat.ne_of_lt (validPc h)

theorem Steps.count {p q : Nat} {m n : Mem} (e : Steps ops p m q n) :
    ∃ k : Nat, 0 < k ∧ Wall.walk Wall.program k (p,toRegs m) = (q,toRegs n) ∧
      ∀ j, j < k → (Wall.walk Wall.program j (p,toRegs m)).1 ≠ Wall.program.halt := by
  change Segment (p,toRegs m) (q,toRegs n)
  induction e with
  | tick h =>
    apply once (by rw [h]; exact Op.noConfusion)
    rw [h]
    rfl
  | yes h v =>
    apply once (by rw [h]; exact Op.noConfusion)
    simp [h,execOp,v]
  | @no p j q z m h v =>
    apply once (by rw [h]; exact Op.noConfusion)
    have same := put_same m j
    rw [v] at same
    simp [h,execOp,v,same]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨k,hk,ek,lk⟩ := ih₁
    obtain ⟨l,hl,el,ll⟩ := ih₂
    refine ⟨k+l, by omega, by rw [walk_add,ek,el], ?_⟩
    intro j hj
    by_cases short : j < k
    · exact lk j short
    · rw [← Nat.add_sub_of_le (Nat.le_of_not_lt short), walk_add, ek]
      exact ll (j-k) (by omega)

theorem Steps.iff_hit {p q : Nat} {m n : Mem} (e : Steps ops p m q n) :
    Wall.Hit Wall.program (p,toRegs m) ↔ Wall.Hit Wall.program (q,toRegs n) := by
  obtain ⟨k,_,dest,live⟩ := e.count
  constructor
  · rintro ⟨j,hj⟩
    have le : k ≤ j := Nat.le_of_not_lt fun lt => live j lt hj
    rw [← Nat.add_sub_of_le le, walk_add, dest] at hj
    exact ⟨j-k,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨k+j, by rw [walk_add,dest]; exact hj⟩

#print axioms walk_add
#print axioms Steps.count
#print axioms Steps.iff_hit
end Micro
