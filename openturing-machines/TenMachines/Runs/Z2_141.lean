module
public import TenMachines.Tables.Z2_141
public meta import TenMachines.Tables.Z2_141
public import OpenTuring.Verification.PackedReplay

@[expose] public section
namespace TenMachines.Z2_141
open OpenTuring.Machine.Packed OpenTuring.PartialRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem original_checkpoint :
    advance (step original) blank 438470 = some checkpoint := by
  replay_segment 128 balanced

theorem revised_checkpoint :
    advance (step revised) blank 393562 = some checkpoint := by
  replay_segment 128 balanced

theorem live : checkpoint.state < revised.workingStates := by decide

end TenMachines.Z2_141
