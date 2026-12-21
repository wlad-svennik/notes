import Symbols
namespace Gate42
open CountUp (I E Letter stack inst F)
open Loose (termB bigl bigr)
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000
@@ROWS@@
def word := wRow1 ++ wRow2 ++ wRow3 ++ wRow4 ++ wRow5 ++ wRow6 ++ wLast ++ wP
def chunk (a b c : Nat) := [rLast a b c,rRow6 a b c,rRow5 a b c,rRow4 a b c,rRow3 a b c,rRow2 a b c,rRow1 a b c]
theorem len : word.length = @@SYMBOLS@@ := by decide
theorem literal (a b c t stk q) :
 word.foldl (inst a c) ⟨t,stack stk,b,q⟩ =
 ⟨rP a b c,stack (chunk a b c ++ t::stk),b,q⟩ := by
 simp only [word,wRow1,wRow2,wRow3,wRow4,wRow5,wRow6,wLast,wP,rRow1,rRow2,rRow3,rRow4,rRow5,rRow6,rLast,rP,List.foldl_append,List.foldl_cons,List.foldl_nil,
   inst,F.push,CountUp.unpair_pair,chunk]
 rfl
theorem dropped (b c) : c ≠ E (rP 0 b c) b :=
 Loose.compare _ _ _ @@BOUND@@
def kept (a b c : Nat) :=
 if a=0 then chunk a b c else rP a b c :: chunk a b c
inductive Generated : Nat → Prop
| zero : Generated 0
| row (a b c n) (p : 0<c) (q : n ∈ kept a b c) : Generated n
| det {u v} : Generated (E u v) → Generated u → Generated v

end Gate42
