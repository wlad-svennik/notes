import Certificates

namespace NF130Transfer
open CountUp (I E)
open Cascade (fst snd smaller)
open Gate42 (recode oddTerm)
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- A deliberately loose elementary numerical majorant. -/
def major (n : Nat) : Nat := 2 ^ (32 ^ (n + 1))

private theorem pair_bound {x y v : Nat} (hv : 1 ≤ v)
    (hx : x ≤ v) (hy : y ≤ v) : E x y ≤ 16 * (v * v) := by
  have hm := Nat.mul_le_mul (show y+x ≤ 2*v by omega)
    (show y+x+1 ≤ 3*v by omega)
  have he : (2*v)*(3*v) = 6*(v*v) := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc v 3 v, Nat.mul_comm v 3,
      Nat.mul_assoc, ← Nat.mul_assoc 2 3]
  rw [he] at hm
  have hs : v ≤ v*v := by
    have h := Nat.mul_le_mul_left v hv
    simpa only [Nat.mul_one] using h
  rw [E, ← Cascade.a_eq y x, Cascade.ap]
  omega

private theorem pair_exp {x y e : Nat}
    (hx : x ≤ 2^e) (hy : y ≤ 2^e) : E x y ≤ 2^(2*e+4) := by
  have h := pair_bound (show 1 ≤ 2^e from Nat.two_pow_pos e) hx hy
  have he : 16 * (2^e * 2^e) = 2^(2*e+4) := by
    rw [← Nat.pow_add, ← Nat.two_mul, Nat.pow_add]
    rw [Nat.mul_comm]
  exact he ▸ h

private theorem atom_exp {x y e : Nat}
    (hx : x ≤ 2^e) (hy : y ≤ 2^e) : I x y ≤ 2^(2*e+4) := by
  exact Nat.le_trans (Nat.le_succ _) (pair_exp hx hy)

private theorem pair_step {x y e : Nat} (he : 0 < e)
    (hx : x ≤ 2^e) (hy : y ≤ 2^e) : E x y ≤ 2^(32*e) := by
  exact Nat.le_trans (pair_exp hx hy)
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem atom_step {x y e : Nat} (he : 0 < e)
    (hx : x ≤ 2^e) (hy : y ≤ 2^e) : I x y ≤ 2^(32*e) := by
  exact Nat.le_trans (Nat.le_succ _) (pair_step he hx hy)

private theorem odd_step (back : Bool) {x y e : Nat} (he : 0 < e)
    (hx : x ≤ 2^e) (hy : y ≤ 2^e) : oddTerm back x y ≤ 2^(32*e) := by
  unfold oddTerm
  split
  · exact pair_step he (Nat.zero_le _) hy
  · rename_i hp
    split
    · have hs := smaller x (Nat.pos_of_ne_zero hp)
      exact pair_step he (by omega) (by omega)
    · have hi := atom_exp hy hx
      have h := pair_exp hi hi
      exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))

private theorem major_child {k n : Nat} (h : k < n) : major k ≤ 2^(32^n) := by
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))

private theorem major_next (n : Nat) : 2^(32*(32^n)) = major n := by
  simp only [major, Nat.pow_succ, Nat.mul_comm 32 (32^n)]

/-- Numeric term recoding has a fixed-height exponential bound. -/
theorem recode_major (back n) : recode back n ≤ major n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : 0 < n
    · have hs := smaller n hn
      have hx := Nat.le_trans (ih (fst n) hs.1) (major_child hs.1)
      have hy := Nat.le_trans (ih (snd n) hs.2) (major_child hs.2)
      rw [recode, dite_eq_left hn]
      split
      · exact (major_next n) ▸ atom_step (Nat.pow_pos (by decide)) hx hy
      · exact (major_next n) ▸ odd_step back (Nat.pow_pos (by decide)) hx hy
    · have hz : n = 0 := by omega
      subst n
      rw [Gate42.recode_zero]
      exact Nat.zero_le _

/-- Numeric formula recoding has the same fixed-height exponential bound. -/
theorem formula_major (back n) : formula back n ≤ major n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : 0 < n
    · have hs := smaller n hn
      rw [formula, dite_eq_left hn]
      split
      · have hx := Nat.le_trans (recode_major back (fst n)) (major_child hs.1)
        have hy := Nat.le_trans (recode_major back (snd n)) (major_child hs.2)
        exact (major_next n) ▸ atom_step (Nat.pow_pos (by decide)) hx hy
      · have hx := Nat.le_trans (ih (fst n) hs.1) (major_child hs.1)
        have hy := Nat.le_trans (ih (snd n) hs.2) (major_child hs.2)
        exact (major_next n) ▸ pair_step (Nat.pow_pos (by decide)) hx hy
    · have hz : n = 0 := by omega
      subst n
      rw [formula_zero]
      exact Nat.zero_le _

/-- Number of recursive visits of the direct term traversal. Arithmetic
operations at a visit are counted separately from this structural count. -/
def recodeCalls (n : Nat) : Nat :=
  if p : 0 < n then 1 + recodeCalls (fst n) + recodeCalls (snd n) else 1
termination_by n
decreasing_by all_goals first | exact (smaller n p).1 | exact (smaller n p).2

/-- Formula traversal includes the term traversals at an atom. -/
def formulaCalls (n : Nat) : Nat :=
  if p : 0 < n then
    if n % 2 = 0 then 1 + recodeCalls (fst n) + recodeCalls (snd n)
    else 1 + formulaCalls (fst n) + formulaCalls (snd n)
  else 1
termination_by n
decreasing_by all_goals first | exact (smaller n p).1 | exact (smaller n p).2

theorem recodeCalls_bound (n) : recodeCalls n + 1 ≤ 2^(n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : 0 < n
    · have hs := smaller n hn
      have hx := Nat.le_trans (ih (fst n) hs.1)
        (Nat.pow_le_pow_right (by decide) (show fst n + 1 ≤ n by omega))
      have hy := Nat.le_trans (ih (snd n) hs.2)
        (Nat.pow_le_pow_right (by decide) (show snd n + 1 ≤ n by omega))
      rw [recodeCalls, dite_eq_left hn, Nat.pow_succ]
      omega
    · have hz : n = 0 := by omega
      subst n
      rw [recodeCalls]
      decide

theorem formulaCalls_bound (n) : formulaCalls n + 1 ≤ 2^(n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : 0 < n
    · have hs := smaller n hn
      rw [formulaCalls, dite_eq_left hn, Nat.pow_succ]
      split
      · have hx := Nat.le_trans (recodeCalls_bound (fst n))
          (Nat.pow_le_pow_right (by decide) (show fst n + 1 ≤ n by omega))
        have hy := Nat.le_trans (recodeCalls_bound (snd n))
          (Nat.pow_le_pow_right (by decide) (show snd n + 1 ≤ n by omega))
        omega
      · have hx := Nat.le_trans (ih (fst n) hs.1)
          (Nat.pow_le_pow_right (by decide) (show fst n + 1 ≤ n by omega))
        have hy := Nat.le_trans (ih (snd n) hs.2)
          (Nat.pow_le_pow_right (by decide) (show snd n + 1 ≤ n by omega))
        omega
    · have hz : n = 0 := by omega
      subst n
      rw [formulaCalls]
      decide

theorem major_mono {a b : Nat} (h : a ≤ b) : major a ≤ major b := by
  exact Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))

namespace Certificate

/-- All explicitly stored natural-number fields are bounded by m. -/
def bounded (m : Nat) : Certificate → Prop
  | .zero => True
  | .row a b c n => a ≤ m ∧ b ≤ m ∧ c ≤ m ∧ n ≤ m
  | .det u v p q => u ≤ m ∧ v ≤ m ∧ p.bounded m ∧ q.bounded m

/-- Number of symbols in a unary-field prefix notation: one constructor
symbol and one terminator for each natural-number field. -/
def writtenSymbols : Certificate → Nat
  | .zero => 1
  | .row a b c n => 5 + a + b + c + n
  | .det u v p q => 3 + u + v + p.writtenSymbols + q.writtenSymbols

theorem translated_bounded (back d m) (h : d.bounded m) :
    (translate back d).bounded (major m) := by
  have rt (x) (hx : x ≤ m) : recode back x ≤ major m :=
    Nat.le_trans (recode_major back x) (major_mono hx)
  have rf (x) (hx : x ≤ m) : formula back x ≤ major m :=
    Nat.le_trans (formula_major back x) (major_mono hx)
  induction d with
  | zero => trivial
  | row a b c n => exact ⟨rt a h.1, rt b h.2.1, rt c h.2.2.1, rf n h.2.2.2⟩
  | det u v p q ihp ihq => exact ⟨rf u h.1, rf v h.2.1, ihp h.2.2.1, ihq h.2.2.2⟩

theorem writtenSymbols_bound (d : Certificate) (m : Nat) (h : d.bounded m) :
    d.writtenSymbols ≤ 5 * (m+1) * d.nodes := by
  induction d with
  | zero => simp only [writtenSymbols, nodes, Nat.mul_one]; omega
  | row a b c n =>
    obtain ⟨ha,hb,hc,hn⟩ := h
    simp only [writtenSymbols, nodes, Nat.mul_one]
    omega
  | det u v p q ihp ihq =>
    obtain ⟨hu,hv,hp,hq⟩ := h
    have hsp := ihp hp
    have hsq := ihq hq
    simp only [writtenSymbols, nodes, Nat.mul_add, Nat.mul_one]
    simp only [Nat.mul_add, Nat.mul_one] at hsp hsq
    omega

theorem translated_writtenSymbols (back d m) (h : d.bounded m) :
    (translate back d).writtenSymbols ≤ 5 * (major m + 1) * d.nodes := by
  have hs := writtenSymbols_bound (translate back d) (major m)
    (translated_bounded back d m h)
  simpa only [translate_nodes] using hs

#print axioms translated_bounded
#print axioms translated_writtenSymbols
end Certificate

#print axioms recodeCalls_bound
#print axioms formulaCalls_bound
#print axioms recode_major
#print axioms formula_major
end NF130Transfer
