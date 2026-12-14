import Gate42

/-!
# Syntactic recoding of finite NF proof certificates
R. Gutin, 14 December 2026.

The source calculus is the six-row calculus obtained by replacing the
diagonal witness of the archived NF130 L row by `E c b`. The other five
rows and both guards are unchanged. The target calculus is the actual
`Gate42.Generated` in the NF130 archive.

This file proves statements about finite derivations, without model
existence. Terms and formulas have different recoding functions. This is
a Lean theorem; elementary resource bounds and internalization in EFA
are separate obligations.
-/

namespace NF130Transfer
open CountUp (I E)
open Cascade (fst snd smaller unI unE)
open Gate42 (recode recode_zero recode_one recode_pos recode_I recode_tag)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Formula translation: atoms translate term children; implication
translates formula children. -/
def formula (back : Bool) (n : Nat) : Nat :=
  if _p : 0 < n then
    if n % 2 = 0 then I (recode back (fst n)) (recode back (snd n))
    else E (formula back (fst n)) (formula back (snd n))
  else 0
termination_by n
decreasing_by all_goals first | exact (smaller n _p).1 | exact (smaller n _p).2

theorem formula_zero (back) : formula back 0 = 0 := by
  rw [formula]
  rfl

theorem formula_I (back x y) :
    formula back (I x y) = I (recode back x) (recode back y) := by
  have ⟨p,q,e⟩ := unI x y
  by_cases z : I x y = 0
  · have g := CountUp.le_left x y
    have f := CountUp.le_right x y
    obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
    simp only [show I 0 0=0 by rfl, formula_zero, recode_zero]
  · rw [formula, dite_eq_left (by omega), ite_eq_left e, p, q]

theorem formula_E (back x y) :
    formula back (E x y) = E (formula back x) (formula back y) := by
  have ⟨p,q,e⟩ := unE x y
  rw [formula, dite_eq_left (by unfold E; omega), ite_eq_right (by omega), p, q]

theorem formula_two (back) : formula back 2 = 2 := by
  change formula back (I 0 1) = I 0 1
  rw [formula_I, recode_zero, recode_one]

theorem recode_eq_zero_iff (back n) : recode back n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_cases hn : n = 0
    · exact hn
    · have hp := recode_pos back n (Nat.pos_of_ne_zero hn)
      omega
  · rintro rfl
    exact recode_zero back

namespace Old

def rL (a b c : Nat) :=
  I (I (I (E 0 (I c (E c b))) (I b (E c b))) (I a b))
    (I (I (E 0 c) b) (I a c))

def chunk (a b c : Nat) :=
  [Gate42.rG a b c, Gate42.rD a b c, Gate42.rK a b c,
   Gate42.rF a b c, rL a b c]

def kept (a b c : Nat) :=
  if a=0 then chunk a b c else Gate42.rX a b c :: chunk a b c

inductive Generated : Nat → Prop
  | zero : Generated 0
  | row (a b c n) (p : 0 < c) (q : n ∈ kept a b c) : Generated n
  | det {u v} : Generated (E u v) → Generated u → Generated v
end Old

theorem forward_L (a b c) (p : 0 < c) :
    formula false (Old.rL a b c) =
      Gate42.rL (recode false a) (recode false b) (recode false c) := by
  simp only [Old.rL, Gate42.rL, formula_I, recode_I, recode_tag,
    Gate42.forward c b p]

theorem backward_L (a b c) (p : 0 < c) :
    formula true (Gate42.rL a b c) =
      Old.rL (recode true a) (recode true b) (recode true c) := by
  simp only [Old.rL, Gate42.rL, formula_I, recode_I, recode_tag,
    Gate42.backward c b p]

theorem translate_F (back a b c) :
    formula back (Gate42.rF a b c) =
      Gate42.rF (recode back a) (recode back b) (recode back c) := by
  simp only [Gate42.rF, formula_I, formula_E, recode_I]

theorem translate_K (back a b c) :
    formula back (Gate42.rK a b c) =
      Gate42.rK (recode back a) (recode back b) (recode back c) := by
  simp only [Gate42.rK, formula_I, recode_I, recode_tag, recode_zero]

theorem translate_D (back a b c) :
    formula back (Gate42.rD a b c) =
      Gate42.rD (recode back a) (recode back b) (recode back c) := by
  simp only [Gate42.rD, formula_I, formula_E, recode_I, recode_tag]

theorem translate_G (back a b c) :
    formula back (Gate42.rG a b c) =
      Gate42.rG (recode back a) (recode back b) (recode back c) := by
  simp only [Gate42.rG, formula_I, recode_I, recode_tag, recode_one]

theorem translate_X (back a b c) :
    formula back (Gate42.rX a b c) =
      Gate42.rX (recode back a) (recode back b) (recode back c) := by
  simp only [Gate42.rX, formula_I, formula_E]

theorem forward_chunk (a b c) (p : 0 < c) :
    (Old.chunk a b c).map (formula false) =
      Gate42.chunk (recode false a) (recode false b) (recode false c) := by
  simp only [Old.chunk, Gate42.chunk, List.map_cons, List.map_nil,
    translate_G, translate_D, translate_K, translate_F, forward_L a b c p]

theorem backward_chunk (a b c) (p : 0 < c) :
    (Gate42.chunk a b c).map (formula true) =
      Old.chunk (recode true a) (recode true b) (recode true c) := by
  simp only [Old.chunk, Gate42.chunk, List.map_cons, List.map_nil,
    translate_G, translate_D, translate_K, translate_F, backward_L a b c p]

theorem forward_kept (a b c) (p : 0 < c) :
    (Old.kept a b c).map (formula false) =
      Gate42.kept (recode false a) (recode false b) (recode false c) := by
  by_cases ha : a = 0
  · simp only [Old.kept, Gate42.kept, ha, recode_zero, ite_true]
    simpa only [recode_zero] using forward_chunk 0 b c p
  · have hr : recode false a ≠ 0 := fun hh => ha ((recode_eq_zero_iff _ _).mp hh)
    simp only [Old.kept, Gate42.kept, ha, hr, ite_false, List.map_cons,
      translate_X, forward_chunk a b c p]

theorem backward_kept (a b c) (p : 0 < c) :
    (Gate42.kept a b c).map (formula true) =
      Old.kept (recode true a) (recode true b) (recode true c) := by
  by_cases ha : a = 0
  · simp only [Old.kept, Gate42.kept, ha, recode_zero, ite_true]
    simpa only [recode_zero] using backward_chunk 0 b c p
  · have hr : recode true a ≠ 0 := fun hh => ha ((recode_eq_zero_iff _ _).mp hh)
    simp only [Old.kept, Gate42.kept, ha, hr, ite_false, List.map_cons,
      translate_X, backward_chunk a b c p]

theorem forward_generated {z} (h : Old.Generated z) :
    Gate42.Generated (formula false z) := by
  induction h with
  | zero => rw [formula_zero]; exact Gate42.Generated.zero
  | row a b c n p q =>
    apply Gate42.Generated.row (recode false a) (recode false b) (recode false c)
      _ (recode_pos false c p)
    rw [← forward_kept a b c p]
    exact List.mem_map_of_mem q
  | det _ _ hi ha =>
    rw [formula_E] at hi
    exact Gate42.Generated.det hi ha

theorem backward_generated {z} (h : Gate42.Generated z) :
    Old.Generated (formula true z) := by
  induction h with
  | zero => rw [formula_zero]; exact Old.Generated.zero
  | row a b c n p q =>
    apply Old.Generated.row (recode true a) (recode true b) (recode true c)
      _ (recode_pos true c p)
    rw [← backward_kept a b c p]
    exact List.mem_map_of_mem q
  | det _ _ hi ha =>
    rw [formula_E] at hi
    exact Old.Generated.det hi ha

/-- Exact finite syntactic target equivalence. -/
theorem generated_two_iff : Old.Generated 2 ↔ Gate42.Generated 2 := by
  constructor
  · intro h
    simpa only [formula_two] using forward_generated h
  · intro h
    simpa only [formula_two] using backward_generated h

#print axioms generated_two_iff
end NF130Transfer
