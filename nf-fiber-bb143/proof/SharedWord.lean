import Gate42
namespace Shared
open CountUp (I E Letter stack inst F)
open Gate42
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def word := wG ++ wX ++ wK ++ wD ++ wL ++ wF ++ wS
def chunk (a b c : Nat) := [rF a b c,rL a b c,rD a b c,rK a b c,rX a b c,rG a b c]
theorem len : word.length = 140 := by decide
theorem literal (a b c t stk q) :
 word.foldl (inst a c) ⟨t,stack stk,b,q⟩ =
 ⟨rS a b c,stack (chunk a b c ++ t::stk),b,q⟩ := by
 simp only [word,wK,wD,wL,wX,wG,wF,wS,rK,rD,rL,rX,rG,rF,rS,List.foldl_append,List.foldl_cons,List.foldl_nil,
   inst,F.push,CountUp.unpair_pair,chunk]
 rfl

def kept (a b c : Nat) :=
 if a=0 then chunk a b c else rS a b c :: chunk a b c
theorem kept_iff (a b c n : Nat) : n ∈ kept a b c ↔ n ∈ Gate42.kept a b c := by
  by_cases h : a = 0 <;> simp [kept, Gate42.kept, chunk, Gate42.chunk, h, or_comm, or_left_comm, or_assoc]
#print axioms kept_iff
end Shared
