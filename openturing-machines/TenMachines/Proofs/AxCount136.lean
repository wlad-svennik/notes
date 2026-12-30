module
public import TenMachines.Files
public import TenMachines.Tables.AxCount136

@[expose] public section
namespace TenMachines.AxCount136
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source : Exact original 136 (include_str "../../data/AxCount136.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem output : Exact revised 136 (include_str "../../revised/AxCount136.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem conditions : Certificate original revised := by
  constructor <;> decide +kernel

theorem equivalent : Stops revised ↔ Stops original :=
  halting_iff conditions

end TenMachines.AxCount136
