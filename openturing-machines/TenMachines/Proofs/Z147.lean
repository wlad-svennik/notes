module
public import TenMachines.Files
public import TenMachines.Tables.Z147

@[expose] public section
namespace TenMachines.Z147
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source : Exact original 147 (include_str "../../data/Z147.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem output : Exact revised 147 (include_str "../../revised/Z147.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem conditions : Certificate original revised := by
  constructor <;> decide +kernel

theorem equivalent : Stops revised ↔ Stops original :=
  halting_iff conditions

end TenMachines.Z147
