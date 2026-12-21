import Weak143
namespace Gate42
open CountUp (I E Letter stack inst F)
open Weak (Raw finite)
open Loose (Model real reject bigl bigr termB Pos sig)
open Tiny (ev atom arrow)
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000
-- Reverse only the term constructors. Formula atoms and implications keep their order.
abbrev an (a b : Nat) := I b a
abbrev pn (a b : Nat) := E b a
def wRow1 : List Letter := [.b,.c,.z,.s,.i,.s,.i,.z,.s,.a,.c,.s,.i,.z,.s,.s,.b,.a,.z,.s,.i,.z,.c,.s,.z,.s,.i,.s,.i,.z,.s,.s,.i,.c,.z,.s,.i,.s,.i,.z,.s,.s]
def rRow1 (a b c : Nat) := I (I (I (E b (E c 0)) 0) (I (E a c) 0)) (I (E (E b (I (E (E a 0) (E (I 0 c) 0)) 0)) (E c 0)) 0)
def wRow2 : List Letter := [.c,.a,.s,.b,.a,.s,.b,.c,.s,.s,.i,.s,.i]
def rRow2 (a b c : Nat) := E (I c a) (E (I b a) (I b c))
def wRow3 : List Letter := [.b,.a,.s,.b,.c,.s,.s,.i,.b,.a,.c,.s,.i,.s,.s]
def rRow3 (a b c : Nat) := I (E (I b a) (I b c)) (I b (E a c))
def wRow4 : List Letter := [.b,.c,.s,.a,.s,.b,.c,.a,.s,.s,.s]
def rRow4 (a b c : Nat) := I (I (I b c) a) (I b (I c a))
def wRow5 : List Letter := [.b,.c,.s,.a,.b,.a,.c,.s,.i,.s,.i,.z,.s,.s,.s,.i]
def rRow5 (a b c : Nat) := E (I b c) (I a (I (E b (E a c)) 0))
def wRow6 : List Letter := [.b,.c,.s,.z,.c,.s,.c,.s,.s,.b,.c,.s,.s]
def rRow6 (_a b c : Nat) := I (I (I b c) (I (I 0 c) c)) (I b c)
def wRow7 : List Letter := [.b,.c,.s,.i,.z,.i,.s,.c,.s]
def rRow7 (_a b c : Nat) := I (I (E b c) 1) c
def wLast : List Letter := [.b,.b,.a,.s,.c,.s,.i,.s,.i,.z,.s,.b,.c,.a,.s,.c,.s,.i,.s,.i,.z,.s,.s]
def rLast (a b c : Nat) := I (I (E b (E (I b a) c)) 0) (I (E b (E (I c a) c)) 0)
def wP : List Letter := [.c,.a,.s,.b,.a,.z,.s,.i,.s,.b,.c,.s,.i,.s,.s,.i]
def rP (a b c : Nat) := E (I c a) (I (I b (E a 0)) (E b c))
def word := wRow1 ++ wRow2 ++ wRow3 ++ wRow4 ++ wRow5 ++ wRow6 ++ wRow7 ++ wLast ++ wP
def chunk (a b c : Nat) := [rLast a b c,rRow7 a b c,rRow6 a b c,rRow5 a b c,rRow4 a b c,rRow3 a b c,rRow2 a b c,rRow1 a b c]
theorem len : word.length = 158 := by decide
theorem literal (a b c t stk q) :
 word.foldl (inst a c) ⟨t,stack stk,b,q⟩ =
 ⟨rP a b c,stack (chunk a b c ++ t::stk),b,q⟩ := by
 simp only [word,wRow1,wRow2,wRow3,wRow4,wRow5,wRow6,wRow7,wLast,wP,rRow1,rRow2,rRow3,rRow4,rRow5,rRow6,rRow7,rLast,rP,List.foldl_append,List.foldl_cons,List.foldl_nil,
   inst,F.push,CountUp.unpair_pair,chunk]
 rfl
theorem dropped (b c) : c ≠ E (rP 0 b c) b :=
 Loose.compare _ _ _ (termB _ _ _ (bigl _ _ _ (bigl _ _ _ (Nat.le_refl _))))
def kept (a b c : Nat) :=
 if a=0 then chunk a b c else rP a b c :: chunk a b c
inductive Generated : Nat → Prop
| zero : Generated 0
| row (a b c n) (p : 0<c) (q : n ∈ kept a b c) : Generated n
| det {u v} : Generated (E u v) → Generated u → Generated v

end Gate42
