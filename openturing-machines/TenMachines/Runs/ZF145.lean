module
public import TenMachines.Tables.ZF145
public meta import TenMachines.Tables.ZF145
public import OpenTuring.Verification.PackedReplay

@[expose] public section
namespace TenMachines.ZF145
open OpenTuring.Machine.Packed OpenTuring.PartialRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem original_checkpoint :
    advance (step original) blank 436482 = some checkpoint := by
  replay_segment 128 balanced

theorem revised_checkpoint :
    advance (step revised) blank 391574 = some checkpoint := by
  replay_segment 128 balanced

theorem live : checkpoint.state < revised.workingStates := by decide

end TenMachines.ZF145
