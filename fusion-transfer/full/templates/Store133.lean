import Carry133
import Compile133
namespace Ranked133
open Port133
open CountUp (stack)
def seed (p : Nat) : M := ⟨0,[],0,p⟩
theorem walking {m : M} {x w r} (p : Ends m x w r) (n : Nat) :
    let a := walk ⟨regs n m,x⟩ w.length
    (a.1=true ↔ Hit m w) ∧ a.2 = ⟨regs (n+1+(run m w).t) (seed (run m w).p),n+1+r⟩ := by
  have fl (m : M) (c : Cmd) : flag (carry n m) c = flag m c := by cases c <;> rfl
  induction p with
  | @last m x h =>
    have e := transported n m (fetch x).1
    simp only [h,ite_true] at e
    simp only [List.length_cons,List.length_nil,walk,advance,regs,issue_fetch,fl,e.1,e.2.1,e.2.2.1,e.2.2.2,ite_true,
      Bool.or_false,hit_cons]
    simp [Hit,pack,carry,seed,stack,run,Nat.add_right_comm (n+1) 1]
  | @more m x w r h p ih =>
    have e := transported n m (fetch x).1
    simp only [h,Bool.false_eq_true,ite_false] at e
    have a := live n (step m (fetch x).1)
    unfold regs at a ih
    simp only [List.length_cons,walk,advance,regs,issue_fetch,fl,e,a,ite_false,hit_cons,Bool.or_eq_true,run,ih.1,ih.2,and_self]

#print axioms walking
end Ranked133
