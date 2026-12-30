import Literal134
import OpenTuring.Verification.PackedReplay
namespace Ax134
open OpenTuring.Machine.Packed OpenTuring.PartialRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def checkpoint : Configuration := ⟨127,
  126633165554229451143449246932340679262491379966069161438959446376724670620869132039177814234135655854743094106077312317126553191153224927771255813654148927041674064588607323860,
  9891⟩

theorem startup :
    advance (step machine) blank 385830 = some checkpoint := by
  replay_segment 128 balanced

theorem live : checkpoint.state < machine.workingStates := by decide +kernel
#print axioms startup
end Ax134
