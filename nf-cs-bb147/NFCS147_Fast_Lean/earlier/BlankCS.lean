import DiagonalCS
import Correspondence
import Ready133

namespace BlankCS
def Halt := ∃ t : Nat, (Boot.run t ⟨0,0,0,0⟩).q = 147
theorem literal : Halt ↔ Gate42.Generated 2 :=
  Micro.packed133.trans Firn133.reaches
theorem nohalt_quotient (h : ¬ Halt) :
    ∃ w : Rising145.Stage Loose.sig, (∀ a b, Rising.Split Loose.sig w.rel a b) ∧
      DiagonalCS.Enhanced (w.cong.model w.laws) :=
  DiagonalCS.lower (fun d => h (literal.mpr d))
#print axioms literal
#print axioms nohalt_quotient
end BlankCS
