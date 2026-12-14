import ReleaseCertificates

/-! Explicit terminated radix coding of finite numerical records. -/
namespace RadixEncoding

def encode (base : Nat) : List Nat → Nat
| [] => 1
| d :: rest => d + base * encode base rest

def decode (base n : Nat) : Option (List Nat) :=
  if _h : 2 ≤ base ∧ base ≤ n then
    (decode base (n / base)).map (fun rest => n % base :: rest)
  else if 2 ≤ base ∧ n = 1 then some [] else none
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem encode_positive {base : Nat} (hb : 2 ≤ base) (xs : List Nat) :
    1 ≤ encode base xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons d rest ih =>
    have hm : base ≤ base * encode base rest := Nat.le_mul_of_pos_right _ (by omega)
    simp only [encode]
    omega

theorem decode_encode {base : Nat} (hb : 2 ≤ base) (xs : List Nat)
    (digits : ∀ d ∈ xs, d < base) : decode base (encode base xs) = some xs := by
  induction xs with
  | nil => simp [encode, decode, hb, show ¬base ≤ 1 by omega]
  | cons d rest ih =>
    have hd := digits d List.mem_cons_self
    have tail := ih (fun n hn => digits n (List.mem_cons_of_mem _ hn))
    have positive := encode_positive hb rest
    have hm : base ≤ base * encode base rest := Nat.le_mul_of_pos_right _ (by omega)
    have guard : 2 ≤ base ∧ base ≤ encode base (d::rest) := ⟨hb, by simp only [encode]; omega⟩
    rw [decode, dite_eq_left guard]
    simp only [encode, Nat.add_mul_div_left _ _ (by omega : 0 < base),
      Nat.div_eq_of_lt hd, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hd, tail, Option.map_some]

theorem encode_bound {base : Nat} (hb : 2 ≤ base) (xs : List Nat)
    (digits : ∀ d ∈ xs, d < base) : encode base xs < base ^ (xs.length+1) := by
  induction xs with
  | nil => simp only [encode, List.length_nil, Nat.zero_add, Nat.pow_one]; omega
  | cons d rest ih =>
    have hd := digits d List.mem_cons_self
    have tail := ih (fun n hn => digits n (List.mem_cons_of_mem _ hn))
    have first : d + base * encode base rest < base * (encode base rest + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have second := Nat.mul_le_mul_left base (show encode base rest + 1 ≤ base^(rest.length+1) by omega)
    have bound := Nat.lt_of_lt_of_le first second
    simpa only [encode, List.length_cons, Nat.pow_succ, Nat.mul_comm base] using bound

theorem pair_bound (x y : Nat) : CountUp.pair x y ≤ (x+y+1)^2 := by
  have hd := Nat.div_le_self ((x+y)*(x+y+1)) 2
  calc
    CountUp.pair x y ≤ (x+y)*(x+y+1)+y := Nat.add_le_add_right hd y
    _ ≤ (x+y)*(x+y+1)+(x+y+1) := Nat.add_le_add_left (by omega) _
    _ = (x+y+1)^2 := by rw [Nat.pow_two]; exact (Nat.succ_mul _ _).symm

#print axioms decode_encode
#print axioms encode_bound
#print axioms pair_bound
end RadixEncoding
