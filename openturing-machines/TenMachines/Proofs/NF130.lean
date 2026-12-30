module
public import TenMachines.Files
public import TenMachines.Tables.NF130

@[expose] public section
namespace TenMachines.NF130
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source : Exact original 130 (include_str "../../data/NF130.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem output : Exact revised 130 (include_str "../../revised/NF130.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem conditions : Certificate original revised := by
  constructor <;> decide +kernel

theorem equivalent : Stops revised ↔ Stops original :=
  halting_iff conditions

end TenMachines.NF130
