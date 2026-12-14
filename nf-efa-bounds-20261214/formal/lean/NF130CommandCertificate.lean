import CommandCertificateBounds
import PortCertificateBounds
import PhysicalCertificateBounds
import Certificates

/-!
Join the quantitative command extraction to the total executable NF130 checker
and then to the old-calculus checker. No promise about checker success is
accepted as an assumption: success follows from an actual command-level Hit.
-/
namespace NF130CommandCertificate
open CommandCertificateBounds
open NF130Transfer

def erase {n : Nat} : Derivation n → Certificate
| .seed => .zero
| .row a b c n _ _ => .row a b c n
| @Derivation.det a b p q => .det a b (erase p) (erase q)

theorem erase_checked {n : Nat} (d : Derivation n) :
    (erase d).check true = some n := by
  induction d with
  | seed => rfl
  | row a b c n hp hq =>
    simp only [erase, Certificate.check, rows, ↓reduceIte,
      hp, hq, and_self]
  | det p q hp hq =>
    simp only [erase, Certificate.check, hp, hq, and_self, ↓reduceIte]

theorem erase_nodes {n : Nat} (d : Derivation n) :
    (erase d).nodes = d.nodes := by
  induction d with
  | seed => rfl
  | row => rfl
  | det p q hp hq =>
    simp only [erase, Certificate.nodes, Derivation.nodes, hp, hq]
    omega

theorem epoch_hit_checked (p : Nat) (word : Ranked133.Word)
    (hit : Ranked133.Hit ⟨0, [], 0, p⟩ word) :
    ∃ d : Certificate, d.check true = some 2 ∧
      d.nodes ≤ 2 ^ (word.length + 1) - 1 := by
  obtain ⟨d, hd⟩ := epoch_hit_certificate p word hit
  exact ⟨erase d, erase_checked d, by simpa only [erase_nodes] using hd⟩

/-- The witness-changing recoding preserves the extracted certificate size. -/
theorem epoch_hit_old_checked (p : Nat) (word : Ranked133.Word)
    (hit : Ranked133.Hit ⟨0, [], 0, p⟩ word) :
    ∃ d : Certificate, d.check false = some 2 ∧
      d.nodes ≤ 2 ^ (word.length + 1) - 1 := by
  obtain ⟨d, checked, size⟩ := epoch_hit_checked p word hit
  exact ⟨Certificate.translate true d, Certificate.translated_target true d checked,
    by simpa only [Certificate.translate_nodes] using size⟩

/-- An actual initial Port trace supplies an executable checked certificate. -/
theorem first_checked (k : Nat) (hit : (Port133.walk Port133.first k).1 = true) :
    ∃ d : Certificate, d.check true = some 2 ∧ d.nodes ≤ 2 ^ (k+1) - 1 := by
  obtain ⟨d, hd⟩ := PortCertificateBounds.first_certificate k hit
  exact ⟨erase d, erase_checked d, by simpa only [erase_nodes] using hd⟩

/-- The same initial trace yields the old calculus certificate at the same size. -/
theorem first_old_checked (k : Nat) (hit : (Port133.walk Port133.first k).1 = true) :
    ∃ d : Certificate, d.check false = some 2 ∧ d.nodes ≤ 2 ^ (k+1) - 1 := by
  obtain ⟨d, checked, size⟩ := first_checked k hit
  exact ⟨Certificate.translate true d, Certificate.translated_target true d checked,
    by simpa only [Certificate.translate_nodes] using size⟩

/-- Literal blank-tape halting yields an executable checked NF130 certificate. -/
theorem physical_checked (t : Nat)
    (halt : (Boot.run t Wall.blank).q = Wall.terminal) :
    ∃ d : Certificate, d.check true = some 2 ∧ d.nodes ≤ 2 ^ (t+2) - 1 := by
  obtain ⟨d, hd⟩ := PhysicalCertificateBounds.physical_certificate t halt
  exact ⟨erase d, erase_checked d, by simpa only [erase_nodes] using hd⟩

/-- The literal halt also yields an old-calculus certificate of the same size. -/
theorem physical_old_checked (t : Nat)
    (halt : (Boot.run t Wall.blank).q = Wall.terminal) :
    ∃ d : Certificate, d.check false = some 2 ∧ d.nodes ≤ 2 ^ (t+2) - 1 := by
  obtain ⟨d, checked, size⟩ := physical_checked t halt
  exact ⟨Certificate.translate true d, Certificate.translated_target true d checked,
    by simpa only [Certificate.translate_nodes] using size⟩

#print axioms erase_checked
#print axioms epoch_hit_checked
#print axioms epoch_hit_old_checked
#print axioms first_checked
#print axioms first_old_checked
#print axioms physical_checked
#print axioms physical_old_checked
end NF130CommandCertificate
