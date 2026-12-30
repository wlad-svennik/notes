module
public import TenMachines.Saving
public import TenMachines.Classic.NF130
public import TenMachines.Runs.NF130
public import TenMachines.Classic.AxCount136
public import TenMachines.Runs.AxCount136
public import TenMachines.Classic.CS143
public import TenMachines.Runs.CS143

@[expose] public section
namespace TenMachines
open OpenTuring.Machine.Packed OpenTuring.PartialRun

namespace NF130

theorem saving : Saves original revised 387810 44298 :=
  saves_after conditions original_checkpoint revised_checkpoint rfl
    (by simp [valid,checkpoint]) live

theorem classic_run :
    Bridge.embed (NFCS.Binary.run revisedTable 387810 ⟨0,0,0⟩) = checkpoint :=
  (Bridge.sameRun revisedAgrees ⟨0,0,0⟩ (Nat.zero_le _) _ _ revised_checkpoint).1

set_option exponentiation.threshold 1024 in
theorem decoded : checkpoint = nfFrame := by rfl

end NF130

namespace AxCount136

theorem saving : Saves original revised 385830 44298 :=
  saves_after conditions original_checkpoint revised_checkpoint rfl
    (by simp [valid,checkpoint]) live

theorem classic_run :
    Bridge.embed (NFCS.Binary.run revisedTable 385830 ⟨0,0,0⟩) = checkpoint :=
  (Bridge.sameRun revisedAgrees ⟨0,0,0⟩ (Nat.zero_le _) _ _ revised_checkpoint).1

set_option exponentiation.threshold 1024 in
theorem decoded : checkpoint = nfFrame := by rfl

end AxCount136

namespace CS143

theorem saving : Saves original revised 386820 44298 :=
  saves_after conditions original_checkpoint revised_checkpoint rfl
    (by simp [valid,checkpoint]) live

theorem classic_run :
    Bridge.embed (NFCS.Binary.run revisedTable 386820 ⟨0,0,0⟩) = checkpoint :=
  (Bridge.sameRun revisedAgrees ⟨0,0,0⟩ (Nat.zero_le _) _ _ revised_checkpoint).1

set_option exponentiation.threshold 1024 in
theorem decoded : checkpoint = nfFrame := by rfl

end CS143

end TenMachines
