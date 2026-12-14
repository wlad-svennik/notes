import RadixEncoding
import CertificateSerialization
import FieldBounds

/-!
An elementary bound on one natural-number certificate code, including its
radix, for the literal published machine. The checker accepts numerical data
only and needs no halting trace or outside radix parameter.
-/
namespace NaturalCertificateBounds
open ReleaseCertificates

def checkCode (base code : Nat) : Option Nat :=
  (RadixEncoding.decode base code).bind checkFields

def checkPacked (code : Nat) : Option Nat :=
  let parts := CountUp.unpair code
  checkCode parts.1 parts.2

def pack (base : Nat) (d : Certificate) : Nat :=
  CountUp.pair base (RadixEncoding.encode base d.fields)

theorem checkPacked_pack {base : Nat} (hb : 2 ≤ base) (d : Certificate)
    (digits : ∀ x ∈ d.fields, x < base) : checkPacked (pack base d) = d.check := by
  simp only [checkPacked, pack, CountUp.unpair_pair, checkCode,
    RadixEncoding.decode_encode hb _ digits, Option.bind_some]
  exact check_fields d

theorem checkCode_sound {base code n : Nat} (valid : checkCode base code = some n) :
    Gate42.Generated n := by
  unfold checkCode at valid
  cases h : RadixEncoding.decode base code with
  | none => simp only [h, Option.bind_none] at valid; cases valid
  | some fields =>
    simp only [h, Option.bind_some] at valid
    exact checkFields_sound valid

theorem checkPacked_sound {code n : Nat} (valid : checkPacked code = some n) :
    Gate42.Generated n := checkCode_sound valid

theorem packed_bound {base count : Nat} (hb : 2 ≤ base) (d : Certificate)
    (digits : ∀ x ∈ d.fields, x < base) (length : d.fields.length ≤ count) :
    pack base d ≤ (base + base^(count+1) + 1)^2 := by
  have h := RadixEncoding.encode_bound hb d.fields digits
  have power := Nat.pow_le_pow_right (by omega : 0 < base) (Nat.succ_le_succ length)
  have full : RadixEncoding.encode base d.fields ≤ base^(count+1) :=
    Nat.le_trans (Nat.le_of_lt h) power
  exact Nat.le_trans (RadixEncoding.pair_bound _ _) (Nat.pow_le_pow_left (by omega) 2)

/-- A linear radix determined by the fixed initial register bound and time. -/
def radix (t : Nat) : Nat := 2*(FieldBounds.initialBound+t+1)+2

/-- A closed elementary expression, with no hidden proof-search function. -/
def certificateBound (t : Nat) : Nat :=
  (radix t + (radix t)^(5*(2^(t+2)-1)+1) + 1)^2

/-- Every literal t-step halt yields an accepted natural certificate below
the displayed elementary bound. No unproved simulation or size premise remains. -/
theorem physical_natural_certificate (t : Nat)
    (halt : (Boot.run t Wall.blank).q = Wall.terminal) :
    ∃ code : Nat, code ≤ certificateBound t ∧ checkPacked code = some 2 := by
  obtain ⟨d, checked, _, length, fields⟩ := FieldBounds.physical_checked t halt
  have hb : 2 ≤ radix t := by unfold radix; omega
  have digits : ∀ x ∈ d.fields, x < radix t := by
    intro x hx
    have h := fields x hx
    unfold radix
    omega
  refine ⟨pack (radix t) d, packed_bound hb d digits length, ?_⟩
  rw [checkPacked_pack hb d digits]
  exact checked

#print axioms checkPacked_pack
#print axioms checkPacked_sound
#print axioms packed_bound
#print axioms physical_natural_certificate
end NaturalCertificateBounds
