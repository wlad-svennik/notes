from generate import BASE,CHECKPOINTS
proofs=BASE/'TenMachines'/'Proofs'
for name in CHECKPOINTS:
    n=len((BASE/'data'/f'{name}.tm').read_text().splitlines())//2
    (proofs/f'{name}.lean').write_text(f'''module
public import TenMachines.Files
public import TenMachines.Tables.{name}

@[expose] public section
namespace TenMachines.{name}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem source : Exact original {n} (include_str "../../data/{name}.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem output : Exact revised {n} (include_str "../../revised/{name}.tm") := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

theorem conditions : Certificate original revised := by
  constructor <;> decide +kernel

theorem equivalent : Stops revised ↔ Stops original :=
  halting_iff conditions

end TenMachines.{name}
''')
