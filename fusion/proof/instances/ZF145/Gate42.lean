import Symbols
namespace Gate42
open CountUp (I E Letter stack inst F)
open Loose (termB bigl bigr)
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000
def wRow1 : List Letter := [.b,.a,.c,.z,.s,.i,.s,.i,.z,.s,.s,.i,.z,.s,.b,.c,.s,.i,.z,.s,.i,.c,.z,.s,.i,.s,.i,.z,.s,.s,.i,.z,.s,.b,.a,.c,.z,.s,.i,.s,.i,.z,.s,.s,.i,.z,.s,.b,.c,.s,.i,.z,.s,.s,.s]
def rRow1 (a b c : Nat) := I (I (E (I (E b (I (E a (E c 0)) 0)) 0) (I (E (E (E b c) 0) (E c 0)) 0)) 0) (I (I (E b (I (E a (E c 0)) 0)) 0) (I (E b c) 0))
def wRow2 : List Letter := [.b,.c,.a,.s,.c,.s,.i,.s,.i,.z,.s,.b,.b,.a,.s,.c,.s,.i,.s,.i,.z,.s,.s]
def rRow2 (a b c : Nat) := I (I (E b (E (I c a) c)) 0) (I (E b (E (I b a) c)) 0)
def wRow3 : List Letter := [.b,.a,.s,.b,.c,.s,.s,.i,.b,.a,.c,.s,.i,.s,.s]
def rRow3 (a b c : Nat) := I (E (I b a) (I b c)) (I b (E a c))
def wRow4 : List Letter := [.b,.c,.a,.s,.s,.b,.c,.s,.a,.s,.s]
def rRow4 (a b c : Nat) := I (I b (I c a)) (I (I b c) a)
def wRow5 : List Letter := [.b,.c,.s,.a,.b,.c,.s,.s,.i,.z,.c,.s,.c,.s,.s,.s]
def rRow5 (a b c : Nat) := I (I b c) (I (E a (I b c)) (I (I 0 c) c))
def wRow6 : List Letter := [.b,.c,.s,.a,.b,.a,.c,.s,.i,.s,.i,.z,.s,.s,.s,.i]
def rRow6 (a b c : Nat) := E (I b c) (I a (I (E b (E a c)) 0))
def wLast : List Letter := [.c,.a,.s,.b,.a,.z,.s,.i,.s,.b,.c,.s,.i,.s,.s,.i]
def rLast (a b c : Nat) := E (I c a) (I (I b (E a 0)) (E b c))
def wP : List Letter := [.c,.a,.s,.b,.a,.s,.b,.c,.s,.s,.i,.s,.i]
def rP (a b c : Nat) := E (I c a) (E (I b a) (I b c))
def word := wRow1 ++ wRow2 ++ wRow3 ++ wRow4 ++ wRow5 ++ wRow6 ++ wLast ++ wP
def chunk (a b c : Nat) := [rLast a b c,rRow6 a b c,rRow5 a b c,rRow4 a b c,rRow3 a b c,rRow2 a b c,rRow1 a b c]
theorem len : word.length = 165 := by decide
theorem literal (a b c t stk q) :
 word.foldl (inst a c) ⟨t,stack stk,b,q⟩ =
 ⟨rP a b c,stack (chunk a b c ++ t::stk),b,q⟩ := by
 simp only [word,wRow1,wRow2,wRow3,wRow4,wRow5,wRow6,wLast,wP,rRow1,rRow2,rRow3,rRow4,rRow5,rRow6,rLast,rP,List.foldl_append,List.foldl_cons,List.foldl_nil,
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
