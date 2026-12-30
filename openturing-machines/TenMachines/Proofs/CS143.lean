module
public import TenMachines.Files
public import TenMachines.Tables.CS143

@[expose] public section
namespace TenMachines.CS143
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source : Exact original 143 (include_str "../../data/CS143.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem output : Exact revised 143 (include_str "../../revised/CS143.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem conditions : Certificate original revised := by
  constructor <;> decide +kernel

theorem equivalent : Stops revised ↔ Stops original :=
  halting_iff conditions

end TenMachines.CS143
