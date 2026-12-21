import Launch
import Physical

namespace Micro
open Port133 (walk arrives)
open Port133 (first)

theorem packed133 :
    (∃ t : Nat, (Boot.run t ⟨0,0,0,0⟩).q = @@STATES@@) ↔ arrives first :=
  (Wall.physical133 short_prefix rfl stack_live cursor_clear).trans start_hit

theorem trigger133 :
    (∃ t : Nat, (Boot.run t ⟨0,0,0,0⟩).q = @@STATES@@) ↔
    ∃ k, (walk first k).1 = false ∧ triggered (walk first k).2 :=
  packed133.trans (first_trigger first)

theorem forever133 :
    (∀ t : Nat, (Boot.run t ⟨0,0,0,0⟩).q ≠ @@STATES@@) ↔
    ∀ k, (walk first k).1 = false := by
  simpa only [arrives,not_exists,Bool.not_eq_true] using not_congr packed133

#print axioms packed133
#print axioms trigger133
#print axioms forever133
end Micro
