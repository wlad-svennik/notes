import Boot
namespace Boot

structure Cut (n : Nat) (x y : Ray) : Prop where
  result : run n x = y

theorem cat {a b c : Ray} {m n : Nat} (h : Cut m a b) (k : Cut n b c) :
    Cut (m+n) a c := ⟨by rw [add,h.result,k.result]⟩
#print axioms cat
end Boot
