import Move

namespace Micro
open Loc

theorem Pair.accumulate {a : Code} {p q : Nat} (h : Pair a p q) (b c l s w r t u : Nat) :
    Steps a p ⟨b,c,l,s,w,r,u,t⟩ q ⟨b,c,0,s,w,r,u+CountUp.pair t l,0⟩ := by
  obtain ⟨incT,testL,incO,movTL,again⟩ := h
  have diagonal (x y : Nat) :
      CountUp.pair x y = CountUp.pair (x+y) 0 + y := by
    simp only [CountUp.pair, Nat.add_zero]
  -- Starting at the inner test, drain L into both O and T and move T to L.
  have sweep (k x o : Nat) :
      Steps a (p+1) ⟨b,c,k,s,w,r,o,x⟩ (p+5) ⟨b,c,x+k,s,w,r,o+k,0⟩ := by
    induction k generalizing x o with
    | zero =>
      refine .trans (.no testL rfl) ?_
      have mv := movTL.run (by decide) ⟨b,c,0,s,w,r,o,x⟩
      simpa [add, put, get] using mv
    | succ k ih =>
      refine .trans (.yes testL (k := k) rfl) (.trans (.tick incO) (.trans (.tick incT) ?_))
      rw [show x + (k+1) = x+1+k by omega, show o + (k+1) = o+1+k by omega]
      exact ih (x+1) (o+1)
  -- The post-move test with L=n+1 adds the nth triangular number to O.
  have finish (n o : Nat) :
      Steps a (p+5) ⟨b,c,n+1,s,w,r,o,0⟩ q ⟨b,c,0,s,w,r,o+CountUp.pair n 0,0⟩ := by
    induction n generalizing o with
    | zero =>
      exact .trans (.yes again (k := 0) rfl) (.trans (sweep 0 0 o) (.no again rfl))
    | succ n ih =>
      refine .trans (.yes again (k := n+1) rfl) (.trans (sweep (n+1) 0 o) ?_)
      have arith : o + CountUp.pair (n+1) 0 = o + (n+1) + CountUp.pair n 0 := by
        rw [CountUp.wrap, diagonal 0 n, Nat.zero_add]
        omega
      rw [Nat.zero_add, arith]
      exact ih (o+(n+1))
  refine .trans (.tick incT) (.trans (sweep l (t+1) u) ?_)
  rw [show t+1+l = (t+l)+1 by omega,
      diagonal t l, Nat.add_comm (CountUp.pair (t+l) 0) l, ← Nat.add_assoc]
  exact finish (t+l) (u+l)

theorem Pair.run {a : Code} {p q : Nat} (h : Pair a p q) (b c l s w r t : Nat) :
    Steps a p ⟨b,c,l,s,w,r,0,t⟩ q ⟨b,c,0,s,w,r,CountUp.pair t l,0⟩ := by
  simpa only [Nat.zero_add] using h.accumulate b c l s w r t 0

#print axioms Pair.accumulate
#print axioms Pair.run
end Micro
