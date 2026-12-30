module
public import TenMachines.Tables.AxCount136
public meta import TenMachines.Tables.AxCount136
public import OpenTuring.Verification.PackedReplay

@[expose] public section
namespace TenMachines.AxCount136
open OpenTuring.Machine.Packed OpenTuring.PartialRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem original_checkpoint :
    advance (step original) blank 430128 = some checkpoint := by
  replay_segment 128 balanced

theorem revised_checkpoint :
    advance (step revised) blank 385830 = some checkpoint := by
  replay_segment 128 balanced

theorem live : checkpoint.state < revised.workingStates := by decide

end TenMachines.AxCount136
