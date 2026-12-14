import PhysicalCertificateBounds

/-!
A total executable certificate checker for the exact calculus of each release.
The same source is compiled against all three Gate42 modules. Natural-number
fields are explicit data, and guards and premise conclusions are checked.
-/
namespace ReleaseCertificates
open CountUp (E)
open CommandCertificateBounds

inductive Certificate where
| seed
| row (a b c conclusion : Nat)
| det (antecedent consequent : Nat) (implication premise : Certificate)
deriving Repr, BEq, DecidableEq

namespace Certificate

def nodes : Certificate → Nat
| .seed => 1
| .row _ _ _ _ => 1
| .det _ _ p q => p.nodes + q.nodes + 1

def check : Certificate → Option Nat
| .seed => some 0
| .row a b c n => if 0 < c ∧ n ∈ Gate42.kept a b c then some n else none
| .det a b p q => if p.check = some (E a b) ∧ q.check = some a then some b else none

theorem check_sound (d : Certificate) {n : Nat} (h : d.check = some n) :
    Gate42.Generated n := by
  induction d generalizing n with
  | seed =>
    simp only [check, Option.some.injEq] at h
    subst n
    exact .zero
  | row a b c n' =>
    simp only [check] at h
    split at h
    · rename_i valid
      have e : n' = n := Option.some.inj h
      subst n
      exact .row a b c n' valid.1 valid.2
    · cases h
  | det a b p q hp hq =>
    simp only [check] at h
    split at h
    · rename_i valid
      have e : b = n := Option.some.inj h
      subst n
      exact .det (hp valid.1) (hq valid.2)
    · cases h

/-- Prefix notation with explicit numerical fields and tags 0, 1, 2. -/
def fields : Certificate → List Nat
| .seed => [0]
| .row a b c n => [1, a, b, c, n]
| .det a b p q => [2, a, b] ++ p.fields ++ q.fields

theorem fields_length (d : Certificate) : d.fields.length ≤ 5 * d.nodes := by
  induction d with
  | seed => decide
  | row => exact Nat.le_refl _
  | det a b p q hp hq =>
    simp only [fields, List.length_append, List.length_cons, List.length_nil, nodes]
    omega

end Certificate

def erase {n : Nat} : Derivation n → Certificate
| .seed => .seed
| .row a b c n _ _ => .row a b c n
| @Derivation.det a b p q => .det a b (erase p) (erase q)

theorem erase_checked {n : Nat} (d : Derivation n) : (erase d).check = some n := by
  induction d with
  | seed => rfl
  | row a b c n hp hq => simp only [erase, Certificate.check, hp, hq, and_self, ↓reduceIte]
  | det p q hp hq => simp only [erase, Certificate.check, hp, hq, and_self, ↓reduceIte]

theorem erase_nodes {n : Nat} (d : Derivation n) : (erase d).nodes = d.nodes := by
  induction d with
  | seed => rfl
  | row => rfl
  | det p q hp hq => simp only [erase, Certificate.nodes, Derivation.nodes, hp, hq]

/-- Finite certificates are complete for the archived inductive calculus. -/
theorem check_complete {n : Nat} (h : Gate42.Generated n) :
    ∃ d : Certificate, d.check = some n := by
  induction h with
  | zero => exact ⟨.seed, rfl⟩
  | row a b c n hp hq => exact ⟨.row a b c n, by simp [Certificate.check, hp, hq]⟩
  | @det a b _ _ hp hq =>
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    exact ⟨.det a b p q, by simp only [Certificate.check, hp, hq, and_self, ↓reduceIte]⟩

theorem generated_iff_checked (n : Nat) :
    Gate42.Generated n ↔ ∃ d : Certificate, d.check = some n :=
  ⟨check_complete, fun ⟨d, h⟩ => d.check_sound h⟩

/-- Literal halting produces a validated certificate of bounded tree size. -/
theorem physical_checked (t : Nat)
    (halt : (Boot.run t Wall.blank).q = Wall.terminal) :
    ∃ d : Certificate, d.check = some 2 ∧
      d.nodes ≤ 2 ^ (t+2) - 1 ∧ d.fields.length ≤ 5 * (2 ^ (t+2) - 1) := by
  obtain ⟨d, hd⟩ := PhysicalCertificateBounds.physical_certificate t halt
  refine ⟨erase d, erase_checked d, ?_, ?_⟩
  · simpa only [erase_nodes] using hd
  · exact Nat.le_trans (Certificate.fields_length _)
      (Nat.mul_le_mul_left _ (by simpa only [erase_nodes] using hd))

#print axioms Certificate.check_sound
#print axioms generated_iff_checked
#print axioms physical_checked
end ReleaseCertificates
