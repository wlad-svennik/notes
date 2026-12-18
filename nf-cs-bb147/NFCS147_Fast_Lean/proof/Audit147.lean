import Classic
import Startup

namespace NFCS.Binary
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem only_stop :
    haltEdges compact = 1 ∧ compact.fetch 44 0 = ⟨false, .left, 147⟩ :=
  ⟨single_stop, rfl⟩

theorem at_startup :
    (run compact 429674 ⟨0,0,0⟩).q = 127 ∧
    (Published.run Published.machine 429674 ⟨0,0,0,0⟩).head = -10 := by
  have e := same_run 429674 ⟨0,0,0,0⟩ (Nat.zero_le _)
  rw [Published.trace, Boot.startup] at e
  constructor
  · exact congrArg Config.q e.symm
  · rw [Published.trace, Boot.startup]

theorem no_early_stop (k : Nat) (hle : k ≤ 429674) :
    (run compact k ⟨0,0,0⟩).q ≠ compact.states := by
  intro h
  have late := run_from_halt compact _ h (429674 - k)
  rw [← run_add, Nat.add_sub_of_le hle] at late
  have contra : (127 : Nat) = 147 :=
    at_startup.1.symm.trans ((congrArg Config.q late).trans (h.trans count))
  exact (by decide : (127 : Nat) ≠ 147) contra

#print axioms only_stop
#print axioms at_startup
#print axioms no_early_stop
end NFCS.Binary
