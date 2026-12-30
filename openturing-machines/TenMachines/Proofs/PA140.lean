module
public import TenMachines.Files
public import TenMachines.Tables.PA140

@[expose] public section
namespace TenMachines.PA140
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source : Exact original 140 (include_str "../../data/PA140.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem output : Exact revised 140 (include_str "../../revised/PA140.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem conditions : Certificate original revised := by
  constructor <;> decide +kernel

theorem equivalent : Stops revised ↔ Stops original :=
  halting_iff conditions

end TenMachines.PA140
