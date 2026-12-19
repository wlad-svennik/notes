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
def wF : List Letter := [.b,.a,.s,.b,.c,.s,.s,.i,.b,.a,.c,.s,.i,.s,.s]
def rF (a b c : Nat) := I (pn (an c b) (an a b)) (an (pn c a) b)
def wB : List Letter := [.b,.a,.s,.b,.c,.s,.i,.s,.i,.z,.s,.c,.a,.s,.b,.c,.s,.i,.s,.i,.z,.s,.s]
def rB (a b c : Nat) := I (an 0 (pn (pn c b) (an a b))) (an 0 (pn (pn c b) (an a c)))
def wM : List Letter := [.b,.c,.s,.i,.a,.s,.z,.z,.i,.s,.c,.a,.i,.i,.z,.s,.i,.s,.s,.i,.s,.i,.z,.s,.z,.s]
def rM (a b c : Nat) := I (an 0 (pn (pn (an (pn 0 (a+2)) c) (an 1 0)) (an a (pn c b)))) 0
def wG : List Letter := [.c,.b,.s,.c,.a,.s,.b,.a,.s,.s,.i,.s,.i]
def rG (a b c : Nat) := E (I c b) (E (I c a) (I b a))
def wH : List Letter := [.b,.c,.s,.a,.b,.c,.s,.i,.s,.i,.z,.s,.a,.s,.s,.i]
def rH (a b c : Nat) := E (I b c) (I (an 0 (pn (pn c b) a)) a)
def wJ : List Letter := [.c,.a,.s,.z,.s,.i,.c,.s,.i,.a,.s,.z,.i,.s,.c,.a,.i,.i,.z,.s,.i,.s,.s]
def rJ (a _b c : Nat) := I (an 1 (an a (pn c (pn 0 (I c a))))) (an (pn 0 (a+2)) c)
def wL : List Letter := [.c,.z,.i,.s,.a,.s,.b,.c,.s,.i,.z,.i,.s,.a,.z,.s,.i,.z,.s,.i,.s,.i,.z,.s,.s]
def rL (a b c : Nat) := I (an a (an 1 c)) (an 0 (pn (pn 0 (E a 0)) (an 1 (pn c b))))
def wD : List Letter := [.c,.a,.c,.s,.i,.z,.i,.z,.s,.i,.s,.s]
def rD (a _b c : Nat) := I c (an (pn 0 1) (pn c a))
def wK : List Letter := [.b,.c,.a,.s,.s,.b,.c,.s,.a,.s,.s]
def rK (a b c : Nat) := I (an (an a c) b) (an a (an c b))
def wP : List Letter := [.c,.a,.s,.b,.a,.s,.i,.b,.z,.c,.s,.s,.s,.s,.i]
def rP (a b c : Nat) := E (I c a) (I (pn a b) (an (an c 0) b))
def word := wL ++ wH ++ wB ++ wM ++ wJ ++ wG ++ wF ++ wK ++ wD ++ wP
def chunk (a b c : Nat) := [rD a b c,rK a b c,rF a b c,rG a b c,rJ a b c,rM a b c,rB a b c,rH a b c,rL a b c]
theorem len : word.length = 179 := by decide
theorem literal (a b c t stk q) :
 word.foldl (inst a c) ⟨t,stack stk,b,q⟩ =
 ⟨rP a b c,stack (chunk a b c ++ t::stk),b,q⟩ := by
 simp only [an,pn,word,wB,wD,wF,wG,wH,wJ,wK,wL,wM,wP,rB,rD,rF,rG,rH,rJ,rK,rL,rM,rP,List.foldl_append,List.foldl_cons,List.foldl_nil,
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
