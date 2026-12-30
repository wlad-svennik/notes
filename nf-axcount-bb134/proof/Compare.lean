import Ops
import Reentry
import Tiles
namespace Micro
open Loc
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem shape133 : Reentry ops7 := by
  unfold Reentry ReentryAt Mov
  decide +kernel

private theorem cancelEntry (b c s w t : Nat) :
    Steps ops7 1812 ⟨b,c,0,s,w,0,0,t⟩ 1810 ⟨b,c,0,s,w,0,0,t⟩ := by
  have inc : ops7 1812 = .up T 1809 := rfl
  have dec : ops7 1809 = .dn T 1810 1815 := rfl
  exact .trans (.tick inc) (.yes dec (k:=t) rfl)

-- Returning through the zero R branch of fetch consumes no cursor field.
-- With B already zero, Load and Star generate I(t,0).
theorem retry133 (c s w t : Nat) :
    Steps ops7 27 ⟨0,c,0,s,w,0,0,t⟩ 1810 ⟨0,c,0,s,w,0,0,CountUp.I t 0⟩ := by
  have test : ops7 27 = .dn R 1831 1777 := by rfl
  have ld : Load ops7 1777 B 1792 := by decide +kernel
  have st : Star ops7 1792 1812 := by decide +kernel
  have e := (ld.run 0 c ⟨t,s,0,w⟩ (.inr (.inl rfl))).trans (st.run 0 c _)
  simp only [CountUp.inst,CountUp.F.push,CountUp.unpair_pair,Buf,get] at e
  exact .trans (.no test rfl) (e.trans (cancelEntry _ _ _ _ _))

theorem compare133 (b c s w t : Nat) :
    Steps ops7 1812 ⟨b,c,0,s,w,0,0,t⟩ 1817
      ⟨0,0,0,s,w,0,0,if c=t+1 then b else 0⟩ :=
  (cancelEntry b c s w t).trans (reenter shape133 retry133 b c s w t)

#print axioms shape133
#print axioms retry133
#print axioms compare133
end Micro
