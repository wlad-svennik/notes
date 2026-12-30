import Head141
import Early141

namespace CS141
open TenMachines

theorem stops_iff_generated : Stops machine ↔ Gate42.Generated 2 :=
  equivalent.trans CountingMachine141.literal_program

theorem agreement :
    Stops machine ↔ NFCS.Binary.Halts NFCS.Binary.compact ⟨0,0,0⟩ :=
  equivalent.trans NFCS.Binary.same_halt.symm

#print axioms verified
#print axioms signed_startup
#print axioms agreement
#print axioms stops_iff_generated
#print axioms Fiber.early141
end CS141
