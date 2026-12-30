import Origin
import Transit
namespace Wall
open Unary

theorem physical133 {s : State} (path : ShortPath first s) (pc : s.1 = 6)
    (hS : 0 < s.2 6) (hW : s.2 7 = 0) :
    (∃ t : Nat, (Boot.run t blank).q = @@STATES@@) ↔ Hit program (7, upd s.2 6 false) := by
  obtain ⟨a,p,go,act⟩ := reachFull path pc hS hW
  obtain ⟨k,x,atX⟩ := go (-10)
  have e : Boot.run (@@STEPS@@+k) blank = lift a x := by rw [Boot.add,seed,atX]
  have f := trace_iff (s:=(7,upd s.2 6 false)) ready act x
  constructor
  · rintro ⟨t,h⟩
    apply f.mp
    refine ⟨t,?_⟩
    rw [← e,← Boot.add,Nat.add_comm,Boot.add,absorbed h]
    exact h
  · intro h
    obtain ⟨t,r⟩ := f.mpr h
    exact ⟨@@STEPS@@+k+t,by rw [Boot.add,e,r]⟩
#print axioms physical133
end Wall
