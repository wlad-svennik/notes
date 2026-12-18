import Original42
import Gate42

/- The two derivation systems have equivalent target formulas.
   This argument uses neither the large consistency proof nor the controller. -/
namespace Equivalence
open CountUp (I E)
open Cascade (fst snd smaller unI unE)
open Gate42 (recode recode_I recode_tag recode_pos recode_zero recode_one
  forward backward diagonal backDiag)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Translate the terms at each relation atom. An odd formula encodes
    implication, so both of its children are translated as formulas. -/
def formula (back : Bool) (n : Nat) : Nat :=
 if _p : 0 < n then
   if n % 2 = 0 then I (recode back (fst n)) (recode back (snd n))
   else E (formula back (fst n)) (formula back (snd n))
 else 0
termination_by n
decreasing_by all_goals first | exact (smaller n _p).1 | exact (smaller n _p).2

theorem zero (back) : formula back 0 = 0 := by rw [formula]; rfl

theorem atom (back x y) :
    formula back (I x y) = I (recode back x) (recode back y) := by
 have ⟨p,q,e⟩ := unI x y
 by_cases z : I x y = 0
 · have g := CountUp.le_left x y
   have f := CountUp.le_right x y
   obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
   rw [z,zero,recode_zero,z]
 · rw [formula,dite_eq_left (by omega),ite_eq_left e,p,q]

theorem arrow (back x y) :
    formula back (E x y) = E (formula back x) (formula back y) := by
 have ⟨p,q,e⟩ := unE x y
 rw [formula,dite_eq_left (by unfold E;omega),ite_eq_right (by omega),p,q]

theorem target (back) : formula back 2 = 2 := by
 change formula back (I 0 1) = I 0 1
 rw [atom,recode_zero,recode_one]

/- In the forward direction, the term translation sends E(x,x) to the
   new CS witness E(x,0). The diagonal L equation follows directly from
   K, D and X, for every possible choice of that witness. -/
section Lens

open Gate42 (Generated get rK rD rX chunk)

private def r0 (x y) := Generated (I x y)

private theorem exchange (x y z) (p : 0<z) (f : r0 x z) (g : r0 x y) : r0 y z :=
 Generated.det (Generated.det (get x y z (rX x y z) p (by simp [chunk])) g) f

private theorem identity0 (x) (p : 0<x) : r0 x x := by
 have q : r0 (I (I 0 (E 0 x)) 1) x := get 1 0 x (rK 1 0 x) p (by simp [chunk])
 exact exchange _ _ _ p q q

private theorem testBack (x u) (p : 0<x) : r0 u (I (Fresh.tst x x) u) := by
 have q : r0 (I (Fresh.tst x x) u) u :=
   Generated.det (get u x x (rD u x x) p (by simp [chunk])) (identity0 x p)
 have t : 0 < I (Fresh.tst x x) u :=
   Nat.zero_lt_of_lt (Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left x (show 0<Fresh.tag x from Nat.succ_pos _))))
 exact exchange _ _ _ t (identity0 _ t) q

private theorem selfLens (x t u) (p : 0<x) :
    r0 (I (Fresh.tst (I x t) (I x t)) u) (I (Fresh.tst x x) u) := by
 have q := Nat.zero_lt_of_lt (Tiny.left t p)
 have d : 0 < I (Fresh.tst x x) u :=
   Nat.zero_lt_of_lt (Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left _ (show 0<Fresh.tag x from Nat.succ_pos _))))
 exact exchange _ _ _ d (testBack _ _ p) (testBack _ _ q)

end Lens

theorem toReduced {n} (pr : Original42.Generated n) :
    Gate42.Generated (formula false n) := by
 induction pr with
 | zero => rw [zero]; exact Gate42.Generated.zero
 | det _ _ f h =>
   rw [arrow] at f
   exact Gate42.Generated.det f h
 | row a b c n p q =>
   let A := recode false a
   let B := recode false b
   let C := recode false c
   have pc : 0 < C := recode_pos _ _ p
   have inner (z) (h : z ∈ Original42.chunk a b c) :
       Gate42.Generated (formula false z) := by
     simp only [Original42.chunk,List.mem_cons,List.not_mem_nil,or_false] at h
     rcases h with (rfl|rfl|rfl|rfl|rfl|rfl)
     · simp only [Original42.rX,arrow,atom]
       exact Gate42.get A B C (Gate42.rX A B C) pc (by simp [Gate42.chunk])
     · simp only [Original42.rG,atom,recode_I,recode_tag,recode_one]
       exact Gate42.get A B C (Gate42.rG A B C) pc (by simp [Gate42.chunk])
     · simp only [Original42.rF,arrow,atom,recode_I]
       exact Gate42.get A B C (Gate42.rF A B C) pc (by simp [Gate42.chunk])
     · by_cases hne : c = b
       · subst b
         simp only [Original42.rL,atom,recode_I,recode_tag]
         exact selfLens _ _ _ pc
       simp only [Original42.rL,atom,recode_I,recode_tag,forward c b p hne]
       exact Gate42.get A B C (Gate42.rL A B C) pc (by simp [Gate42.chunk])
     · simp only [Original42.rD,arrow,atom,recode_I,recode_tag]
       exact Gate42.get A B C (Gate42.rD A B C) pc (by simp [Gate42.chunk])
     · simp only [Original42.rK,atom,recode_I,recode_tag,recode_zero]
       exact Gate42.get A B C (Gate42.rK A B C) pc (by simp [Gate42.chunk])
   unfold Original42.kept at q
   split at q
   · exact inner _ q
   · rename_i h
     rcases List.mem_cons.mp q with eq|typ
     · subst n
       have ha := Nat.pos_of_ne_zero h
       have pa : 0 < A := recode_pos _ _ ha
       simp only [Original42.rCS,atom,Original42.left,Original42.right,Original42.guard,Original42.trial,Original42.upR,Original42.downP,Original42.argD,Original42.wit,
         Fresh.tst,Fresh.tag,Fresh.wh,recode_I,recode_tag,recode_zero,diagonal a ha]
       exact Gate42.Generated.row A B C (Gate42.rCS C A) pc
         (by simp [Gate42.kept,Nat.ne_of_gt pa])
     · exact inner _ typ

theorem toOriginal {n} (pr : Gate42.Generated n) :
    Original42.Generated (formula true n) := by
 induction pr with
 | zero => rw [zero]; exact Original42.Generated.zero
 | det _ _ f h =>
   rw [arrow] at f
   exact Original42.Generated.det f h
 | row a b c n p q =>
   let A := recode true a
   let B := recode true b
   let C := recode true c
   have pc : 0 < C := recode_pos _ _ p
   have inner (z) (h : z ∈ Gate42.chunk a b c) :
       Original42.Generated (formula true z) := by
     simp only [Gate42.chunk,List.mem_cons,List.not_mem_nil,or_false] at h
     rcases h with (rfl|rfl|rfl|rfl|rfl|rfl)
     · simp only [Gate42.rX,arrow,atom]
       exact Original42.get A B C (Original42.rX A B C) pc (by simp [Original42.chunk])
     · simp only [Gate42.rG,atom,recode_I,recode_tag,recode_one]
       exact Original42.get A B C (Original42.rG A B C) pc (by simp [Original42.chunk])
     · simp only [Gate42.rF,arrow,atom,recode_I]
       exact Original42.get A B C (Original42.rF A B C) pc (by simp [Original42.chunk])
     · simp only [Gate42.rL,atom,recode_I,recode_tag,backward c b p]
       exact Original42.get A B C (Original42.rL A B C) pc (by simp [Original42.chunk])
     · simp only [Gate42.rD,arrow,atom,recode_I,recode_tag]
       exact Original42.get A B C (Original42.rD A B C) pc (by simp [Original42.chunk])
     · simp only [Gate42.rK,atom,recode_I,recode_tag,recode_zero]
       exact Original42.get A B C (Original42.rK A B C) pc (by simp [Original42.chunk])
   unfold Gate42.kept at q
   split at q
   · exact inner _ q
   · rename_i h
     rcases List.mem_cons.mp q with eq|typ
     · subst n
       have ha := Nat.pos_of_ne_zero h
       have pa : 0 < A := recode_pos _ _ ha
       simp only [Gate42.rCS,atom,Gate42.actualLeft,Gate42.actualRight,Gate42.actualGuard,Gate42.actualTrial,Gate42.upR,Gate42.downP,Gate42.actualD,Gate42.actualWit,
         Fresh.tst,Fresh.tag,Fresh.wh,recode_I,recode_tag,recode_zero,backDiag a ha]
       exact Original42.Generated.row A B C (Original42.rCS C A) pc
         (by simp [Original42.kept,Nat.ne_of_gt pa])
     · exact inner _ typ


theorem generated_iff : Original42.Generated 2 ↔ Gate42.Generated 2 := by
 constructor
 · intro h
   have t := toReduced h
   rw [target] at t
   exact t
 · intro h
   have t := toOriginal h
   rw [target] at t
   exact t

#print axioms generated_iff
end Equivalence
