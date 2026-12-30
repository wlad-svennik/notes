module
public import TenMachines.Tables.NF130
public meta import TenMachines.Tables.NF130
public import OpenTuring.Verification.PackedReplay

@[expose] public section
namespace TenMachines.NF130
open OpenTuring.Machine.Packed OpenTuring.PartialRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem original_checkpoint :
    advance (step original) blank 432108 = some checkpoint := by
  replay_segment 128 balanced

theorem revised_checkpoint :
    advance (step revised) blank 387810 = some checkpoint := by
  replay_segment 128 balanced

theorem live : checkpoint.state < revised.workingStates := by decide

end TenMachines.NF130
