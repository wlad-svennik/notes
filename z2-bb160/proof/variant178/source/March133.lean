import Actions133
import Quartic
namespace Ranked133
open FixedFields (half tail)
open CountUp (unpair rest_le)
def stop (m : M) : Cmd → Bool
 | .man _ => m.s.isEmpty
 | .mode _ => m.s.isEmpty
 | .ax .. => false

theorem fetch_two (x : Nat) : (fetch x).2 ≤ tail (tail x) := Nat.le_of_eq (fetch_rest _)
theorem fetch_lt {x : Nat} (h : x ≠ 0) : (fetch x).2 < x := by
  have e := fetch_two x
  have b := half x
  have c := half (tail x)
  omega

inductive Ends : M → Nat → Word → Nat → Prop
 | last {m : M} {n : Nat} (h : stop m (fetch n).1 = true) :
    Ends m n [(fetch n).1] (fetch n).2
 | more {m : M} {n : Nat} {w : Word} {r : Nat} (h : stop m (fetch n).1 = false)
      (p : Ends (step m (fetch n).1) (fetch n).2 w r) :
    Ends m n ((fetch n).1::w) r

def play (m : M) (x : Nat) : Word × Nat :=
 if h : x=0 then (List.replicate (m.s.length+1) (.man 0),0)
 else if stop m (fetch x).1 then ([(fetch x).1],(fetch x).2)
 else
   let v := play (step m (fetch x).1) (fetch x).2
   ((fetch x).1::v.1,v.2)
termination_by x
decreasing_by exact fetch_lt h

theorem idle (m : M) :
    Ends m 0 (List.replicate (m.s.length+1) (.man 0)) 0 := by
  obtain ⟨t,s,h,p⟩ := m
  induction s generalizing t h with
  | nil => exact Ends.last (n:=0) (m:=⟨t,[],h,p⟩) rfl
  | cons x l ih =>
    rw [List.replicate_succ]
    exact Ends.more (n:=0) (m:=⟨t,x::l,h,p⟩) rfl (ih t x)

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
        exact Ends.more (Bool.eq_false_iff.mpr hs) (ih _ (fetch_lt hx) _)

theorem noempty {m : M} (hs : m.s ≠ []) (c : Cmd) : stop m c = false := by
  cases c <;> simp [stop,hs]

theorem drop_le (m : M) (c : Cmd) : m.s.length ≤ (step m c).s.length+1 := by
  cases c with
  | man d => simp [step,feed]; omega
  | mode => simp [step,feed]; omega
  | ax => simp [step,feed]; omega

namespace Ends
variable {m : M} {x : Nat} {w : Word} {r : Nat}

theorem le (p : Ends m x w r) : r ≤ x := by
  induction p with
  | last => exact fetch_le _
  | more _ _ ih => exact Nat.le_trans ih (fetch_le _)

theorem twice (p : Ends m x w r) : r ≤ tail (tail x) := by
  cases p with
  | last => exact fetch_two _
  | more _ p => exact Nat.le_trans p.le (fetch_two _)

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
    · have l : r ≤ x := Nat.le_trans p.le (fetch_le _);omega
    apply ih
    have := drop_le m (fetch x).1
    have := fetch_lt hx
    omega
theorem change (h : Ends m x w r) (t : M) (eq : t.s.length=m.s.length) :
    Ends t x w r := by
  have st (m t : M) (e : t.s.length=m.s.length) (c : Cmd) :
      stop t c = stop m c := by
    have z : t.s.isEmpty=m.s.isEmpty := Bool.eq_iff_iff.mpr (by rw [List.isEmpty_iff_length_eq_zero,List.isEmpty_iff_length_eq_zero,e])
    cases c <;> simp [stop,z]
  have sz (m t : M) (e : t.s.length=m.s.length) (c : Cmd) :
      (step t c).s.length=(step m c).s.length := by
    cases c with
    | man => simp [step,feed,e]
    | mode => simp [step,feed,e]
    | ax => rw [axlen,axlen,e]
  induction h generalizing t with
  | last p => exact .last ((st _ _ eq _).trans p)
  | more p _ ih => exact .more ((st _ _ eq _).trans p) (ih _ (sz _ _ eq _))

end Ends
#print axioms valid
#print axioms Ends.safe
end Ranked133
