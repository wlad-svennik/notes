import Seed
import Startup
namespace Wall
open Unary
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
theorem seed : Boot.run @@STEPS@@ blank = lift start (-10) := by
  rw [blank,Boot.startup]
  decide +kernel

#print axioms seed
end Wall
