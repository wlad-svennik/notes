module
public import TenMachines.Files
public import TenMachines.Tables.ZF145

@[expose] public section
namespace TenMachines.ZF145
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source : Exact original 145 (include_str "../../data/ZF145.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem output : Exact revised 145 (include_str "../../revised/ZF145.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem conditions : Certificate original revised := by
  constructor <;> decide +kernel

theorem equivalent : Stops revised ↔ Stops original :=
  halting_iff conditions

end TenMachines.ZF145
