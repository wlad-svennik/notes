import Ops
import Startup
import Trace
namespace Wall
open Unary
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def seed141 : Micro.Mem := ⟨1,0,0,10,0,3,0,8⟩
def registers141 : Regs := Micro.toRegs seed141
def enter141 := rt 127 (bits 39 549755813844) (bits 11 1699 ++ suffix)
def start141 := drive enter141 registers141 33

theorem cold141 : Boot.run 17548 ⟨0,0,0,0⟩ = lift start141 (-10) := by
  rw [Boot.startup]
  decide +kernel

theorem first141 : active program 1996 registers141 33 start141 := by
  have h : Holds 161 registers141 := by
    unfold Holds
    decide +kernel
  exact checked h 33 (k:=6) (a:=enter141) (by decide +kernel)

theorem physical141 (ready : Closed program) :
    (∃ t : Nat, (Boot.run t ⟨0,0,0,0⟩).q = 141) ↔
    Hit program (1996,registers141) := by
  have f := trace_iff ready (s := (1996,registers141)) first141 (-10)
  constructor
  · rintro ⟨t,h⟩
    apply f.mp
    refine ⟨t,?_⟩
    rw [← cold141,← Boot.add,Nat.add_comm,Boot.add,absorbed h]
    exact h
  · intro h
    obtain ⟨t,r⟩ := f.mpr h
    exact ⟨17548+t,by rw [Boot.add,cold141,r]⟩

#print axioms cold141
#print axioms first141
#print axioms physical141
end Wall
