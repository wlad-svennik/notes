module
public import TenMachines.Files
public import TenMachines.Tables.Z150

@[expose] public section
namespace TenMachines.Z150
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source : Exact original 150 (include_str "../../data/Z150.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem output : Exact revised 150 (include_str "../../revised/Z150.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem conditions : Certificate original revised := by
  constructor <;> decide +kernel

theorem equivalent : Stops revised ↔ Stops original :=
  halting_iff conditions

end TenMachines.Z150
