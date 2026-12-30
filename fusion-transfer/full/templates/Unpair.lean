import Move
namespace Micro
open Loc
open CountUp (unpair nxt)

namespace Unpair
variable {a : Code} {p q : Nat} {x : Loc}

-- At p the source has k units left, and the two scratch slots record
-- unpair n for the number n consumed so far.
private def frame (m : Mem) (x : Loc) (k : Nat) (u : Nat × Nat) : Mem :=
  put (put (put m L u.1) O u.2) x k

private theorem rotate (h : Unpair a p x q) (m : Mem) (k : Nat) (u : Nat × Nat)
    (nl : x ≠ L) (no : x ≠ O) :
    Steps a p (frame m x (k+1) u) p (frame m x k (nxt u)) := by
  obtain ⟨hx,hl,ho,hm,hi,_⟩ := h
  have d : Steps a p (frame m x (k+1) u) (p+1) (frame m x k u) := by
    have f := Steps.yes (m:=frame m x (k+1) u) (k:=k) hx (get_put _ _ _)
    simpa only [frame,put_twice] using f
  apply d.trans
  rcases u with ⟨_|l,o⟩
  · have z : get (frame m x k (0,o)) L = 0 := by
      simp only [frame,get_away _ _ nl,get_away _ _ (show O ≠ L by decide),get_put]
    have f := Mov.run hm (by decide) (frame m x k (0,o))
    have g := (Steps.no hl z).trans (f.trans (.tick hi))
    simpa only [frame,add,nxt,get_away _ _ nl,get_away _ _ no,
      get_away _ _ (show O ≠ L by decide),get_put,Nat.zero_add,
      put_swap _ _ _ nl,put_swap _ _ _ no,put_swap _ _ _ (show O ≠ L by decide),
      put_twice] using g
  · have v : get (frame m x k (l+1,o)) L = l+1 := by
      simp only [frame,get_away _ _ nl,get_away _ _ (show O ≠ L by decide),get_put]
    have g := (Steps.yes hl v).trans (.tick ho)
    simpa only [frame,nxt,get_away _ _ no,get_away _ _ (show L ≠ O by decide),
      get_put,put_swap _ _ _ nl,put_swap _ _ _ no,
      put_swap _ _ _ (show O ≠ L by decide),put_twice] using g

private theorem loop (h : Unpair a p x q) (m : Mem) (eo : m.o = 0)
    (nl : x ≠ L) (no : x ≠ O) (k n : Nat) :
    Steps a p (frame m x k (unpair n)) q
      (put (put m L (unpair (n+k)).1) x (unpair (n+k)).2) := by
  induction k generalizing n with
  | zero =>
    have g := (Steps.no (m:=frame m x 0 (unpair n)) h.1 (get_put _ _ _)).trans
      (Mov.run h.2.2.2.2.2 (Ne.symm no) _)
    have z : put (put m L (unpair n).1) O 0 = put m L (unpair n).1 := by
      rw [put_swap _ _ _ (show L ≠ O by decide)]
      have w : put m O 0 = m := by
        change get m O = 0 at eo
        rw [←eo,put_same]
      rw [w]
    simpa only [frame,add,get_put,get_away _ _ no,Nat.zero_add,Nat.add_zero,
      put_twice,put_swap _ _ _ no,z] using g
  | succ k ih =>
    apply (rotate h m k (unpair n) nl no).trans
    rw [show n+(k+1) = n+1+k by omega]
    exact ih (n+1)

theorem run (h : Unpair a p x q) (m : Mem) (el : m.l=0) (eo : m.o=0)
    (nl : x ≠ L) (no : x ≠ O) :
    Steps a p m q (put (put m L (unpair (get m x)).1) x (unpair (get m x)).2) := by
  have g := loop h m eo nl no (get m x) 0
  have w : frame m x (get m x) (unpair 0) = m := by
    change get m L = 0 at el
    change get m O = 0 at eo
    change put (put (put m L 0) O 0) x (get m x) = m
    have e : put m L 0 = m := by rw [←el,put_same]
    rw [e,←eo,put_same,put_same]
  rwa [w,Nat.zero_add] at g

end Unpair
#print axioms Unpair.run
end Micro
