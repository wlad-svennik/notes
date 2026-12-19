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
def wJ : List Letter := [.c,.b,.i,.z,.s,.i,.s,.b,.c,.s,.z,.s,.i,.c,.s,.i,.b,.s,.z,.i,.s,.s]
def rJ (_a b c : Nat) := I (an (pn 0 (b+1)) c) (an 1 (an b (pn c (pn 0 (I b c)))))
def wD : List Letter := [.b,.c,.s,.i,.z,.i,.s,.i,.z,.s,.c,.s]
def rD (_a b c : Nat) := I (an 0 (pn 1 (pn c b))) c
def wL : List Letter := [.c,.z,.i,.a,.s,.s,.b,.c,.s,.i,.z,.i,.s,.z,.a,.s,.i,.z,.s,.i,.s,.i,.z,.s,.s]
def rL (a b c : Nat) := I (an (an a 1) c) (an 0 (pn (pn 0 (E 0 a)) (an 1 (pn c b))))
def wB : List Letter := [.c,.a,.s,.b,.c,.s,.i,.s,.i,.z,.s,.b,.a,.s,.b,.c,.s,.i,.s,.i,.z,.s,.s]
def rB (a b c : Nat) := I (an 0 (pn (pn c b) (an a c))) (an 0 (pn (pn c b) (an a b)))
def wG : List Letter := [.c,.a,.s,.b,.a,.s,.b,.c,.s,.s,.i,.s,.i]
def rG (a b c : Nat) := E (I c a) (E (I b a) (I b c))
def wF : List Letter := [.b,.a,.s,.b,.c,.s,.s,.i,.b,.a,.c,.s,.i,.s,.s]
def rF (a b c : Nat) := I (pn (an c b) (an a b)) (an (pn c a) b)
def wK : List Letter := [.b,.c,.s,.a,.s,.b,.c,.a,.s,.s,.s]
def rK (a b c : Nat) := I (an a (an c b)) (an (an a c) b)
def wH : List Letter := [.b,.c,.s,.a,.a,.b,.c,.s,.i,.s,.i,.z,.s,.s,.s,.i]
def rH (a b c : Nat) := E (I b c) (I a (an 0 (pn (pn c b) a)))
def wM : List Letter := [.z,.a,.c,.s,.i,.b,.s,.z,.i,.i,.c,.b,.i,.z,.s,.i,.s,.s,.i,.s,.i,.z,.s,.s]
def rM (a b c : Nat) := I 0 (an 0 (pn (pn (an (pn 0 (b+1)) c) (an 1 0)) (an b (pn c a))))
def wP : List Letter := [.c,.a,.s,.b,.z,.a,.s,.s,.b,.c,.s,.i,.s,.s,.i]
def rP (a b c : Nat) := E (I c a) (I (an (an a 0) b) (pn c b))
def word := wJ ++ wD ++ wL ++ wB ++ wG ++ wF ++ wK ++ wH ++ wM ++ wP
def chunk (a b c : Nat) := [rM a b c,rH a b c,rK a b c,rF a b c,rG a b c,rB a b c,rL a b c,rD a b c,rJ a b c]
theorem len : word.length = 176 := by decide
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
