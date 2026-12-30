import Literal141
import OpenTuring.Verification.PackedReplay

namespace CS141
open OpenTuring.Machine.Packed OpenTuring.PartialRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def checkpoint : Configuration := ⟨127, 1946902071346348872452778483515348, 9891⟩

theorem startup :
    advance (step machine) blank 17548 = some checkpoint := by
  replay_segment 128 balanced

theorem live : checkpoint.state < machine.workingStates := by decide +kernel
#print axioms startup
#print axioms live
end CS141
