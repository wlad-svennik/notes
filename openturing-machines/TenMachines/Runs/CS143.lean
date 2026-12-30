module
public import TenMachines.Tables.CS143
public meta import TenMachines.Tables.CS143
public import OpenTuring.Verification.PackedReplay

@[expose] public section
namespace TenMachines.CS143
open OpenTuring.Machine.Packed OpenTuring.PartialRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem original_checkpoint :
    advance (step original) blank 431118 = some checkpoint := by
  replay_segment 128 balanced

theorem revised_checkpoint :
    advance (step revised) blank 386820 = some checkpoint := by
  replay_segment 128 balanced

theorem live : checkpoint.state < revised.workingStates := by decide

end TenMachines.CS143
