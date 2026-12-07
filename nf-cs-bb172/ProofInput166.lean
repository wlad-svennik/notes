import RawInstances
import NFCSRawCommands
import LiteralTableFiles

namespace NFCS
open Controller Commands Binary

/-- Every input and fuel budget, including the final command tested with zero renewals left. -/
theorem ten166_fuel (n k : Nat) : Halts ten166 (proofInput n k) ↔
    Variant.stock.fuelDetects (k+1) n ⟨0,[],0,0,0⟩ := by
  rw [ten166_input_halts_iff,←NativeAX.ten_raw_accept_iff]
  simp only [raw_iff_detect tenCorrect tenRawOK (tenInitialGood n)]

theorem nine166_fuel (n k : Nat) : Halts nine166 (proofInput n k) ↔
    Variant.ranked.fuelDetects (k+1) n ⟨0,[],0,0,0⟩ := by
  rw [nine166_input_halts_iff,←NativeAX.nine_raw_accept_iff]
  simp only [raw_iff_detect nineCorrect nineRawOK (nineInitialGood n)]

theorem ten166_halts_iff_ground : (∃ n, Halts ten166 (proofInput n n)) ↔ Positive.Deriv 3 := by
  simp only [ten166_fuel]
  exact fuel_input_iff_ground .stock

theorem nine166_halts_iff_ground : (∃ n, Halts nine166 (proofInput n n)) ↔ Literal.Derivable Literal.ten 3 := by
  simp only [nine166_fuel]
  exact fuel_input_iff_ground .ranked

#print axioms ten166_fuel
#print axioms nine166_fuel
#print axioms ten166_halts_iff_ground
#print axioms nine166_halts_iff_ground
end NFCS
