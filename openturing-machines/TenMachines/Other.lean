module
public import TenMachines.Saving
public import TenMachines.Classic.PA140
public import TenMachines.Runs.PA140
public import TenMachines.Classic.Z2_139
public import TenMachines.Runs.Z2_139
public import TenMachines.Classic.Z2_141
public import TenMachines.Runs.Z2_141
public import TenMachines.Classic.ZF143
public import TenMachines.Runs.ZF143
public import TenMachines.Classic.ZF145
public import TenMachines.Runs.ZF145
public import TenMachines.Classic.Z147
public import TenMachines.Runs.Z147
public import TenMachines.Classic.Z150
public import TenMachines.Runs.Z150

@[expose] public section
namespace TenMachines
open OpenTuring.Machine.Packed OpenTuring.PartialRun

namespace PA140

theorem saving : Saves original revised 387598 44908 :=
  saves_after conditions original_checkpoint revised_checkpoint rfl
    (by simp [valid,checkpoint]) live

theorem classic_run :
    Bridge.embed (NFCS.Binary.run revisedTable 387598 ⟨0,0,0⟩) = checkpoint :=
  (Bridge.sameRun revisedAgrees ⟨0,0,0⟩ (Nat.zero_le _) _ _ revised_checkpoint).1

set_option exponentiation.threshold 1024 in
theorem decoded : checkpoint = otherFrame := by rfl

end PA140

namespace Z2_139

theorem saving : Saves original revised 387598 44908 :=
  saves_after conditions original_checkpoint revised_checkpoint rfl
    (by simp [valid,checkpoint]) live

theorem classic_run :
    Bridge.embed (NFCS.Binary.run revisedTable 387598 ⟨0,0,0⟩) = checkpoint :=
  (Bridge.sameRun revisedAgrees ⟨0,0,0⟩ (Nat.zero_le _) _ _ revised_checkpoint).1

set_option exponentiation.threshold 1024 in
theorem decoded : checkpoint = otherFrame := by rfl

end Z2_139

namespace Z2_141

theorem saving : Saves original revised 393562 44908 :=
  saves_after conditions original_checkpoint revised_checkpoint rfl
    (by simp [valid,checkpoint]) live

theorem classic_run :
    Bridge.embed (NFCS.Binary.run revisedTable 393562 ⟨0,0,0⟩) = checkpoint :=
  (Bridge.sameRun revisedAgrees ⟨0,0,0⟩ (Nat.zero_le _) _ _ revised_checkpoint).1

set_option exponentiation.threshold 1024 in
theorem decoded : checkpoint = otherFrame := by rfl

end Z2_141

namespace ZF143

theorem saving : Saves original revised 391574 44908 :=
  saves_after conditions original_checkpoint revised_checkpoint rfl
    (by simp [valid,checkpoint]) live

theorem classic_run :
    Bridge.embed (NFCS.Binary.run revisedTable 391574 ⟨0,0,0⟩) = checkpoint :=
  (Bridge.sameRun revisedAgrees ⟨0,0,0⟩ (Nat.zero_le _) _ _ revised_checkpoint).1

set_option exponentiation.threshold 1024 in
theorem decoded : checkpoint = otherFrame := by rfl

end ZF143

namespace ZF145

theorem saving : Saves original revised 391574 44908 :=
  saves_after conditions original_checkpoint revised_checkpoint rfl
    (by simp [valid,checkpoint]) live

theorem classic_run :
    Bridge.embed (NFCS.Binary.run revisedTable 391574 ⟨0,0,0⟩) = checkpoint :=
  (Bridge.sameRun revisedAgrees ⟨0,0,0⟩ (Nat.zero_le _) _ _ revised_checkpoint).1

set_option exponentiation.threshold 1024 in
theorem decoded : checkpoint = otherFrame := by rfl

end ZF145

namespace Z147

theorem saving : Saves original revised 11849 530 :=
  saves_after conditions original_checkpoint revised_checkpoint rfl
    (by simp [valid,checkpoint]) live

theorem classic_run :
    Bridge.embed (NFCS.Binary.run revisedTable 11849 ⟨0,0,0⟩) = checkpoint :=
  (Bridge.sameRun revisedAgrees ⟨0,0,0⟩ (Nat.zero_le _) _ _ revised_checkpoint).1

end Z147

namespace Z150

theorem saving : Saves original revised 388592 44908 :=
  saves_after conditions original_checkpoint revised_checkpoint rfl
    (by simp [valid,checkpoint]) live

theorem classic_run :
    Bridge.embed (NFCS.Binary.run revisedTable 388592 ⟨0,0,0⟩) = checkpoint :=
  (Bridge.sameRun revisedAgrees ⟨0,0,0⟩ (Nat.zero_le _) _ _ revised_checkpoint).1

set_option exponentiation.threshold 1024 in
theorem decoded : checkpoint = otherFrame := by rfl

end Z150

end TenMachines
