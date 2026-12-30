module
public import TenMachines.Files
public import TenMachines.Tables.Z2_141

@[expose] public section
namespace TenMachines.Z2_141
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source : Exact original 141 (include_str "../../data/Z2_141.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem output : Exact revised 141 (include_str "../../revised/Z2_141.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem conditions : Certificate original revised := by
  constructor <;> decide +kernel

theorem equivalent : Stops revised ↔ Stops original :=
  halting_iff conditions

end TenMachines.Z2_141
