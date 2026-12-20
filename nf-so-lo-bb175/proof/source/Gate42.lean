import Weak143
namespace Gate42
open CountUp (I E Letter stack inst F)
open Weak (Raw finite)
open Loose (Model real reject bigl bigr termB Pos sig)
open Tiny (ev atom arrow)
set_option maxRecDepth 76000
set_option maxHeartbeats 49000000
-- Reverse only the term constructors. Formula atoms and implications keep their order.
abbrev an (a b : Nat) := I b a
abbrev pn (a b : Nat) := E b a
def wA : List Letter := [.z,.i,.c,.s,.i,.z,.s,.z,.i,.c,.s,.i,.z,.s,.a,.s,.s,.i,.z,.s,.z,.i,.c,.s,.i,.z,.s,.a,.z,.i,.s,.z,.s,.i,.s,.i,.z,.s,.s]
def rA (a _b c : Nat) := (I (I (E (I (E (Nat.succ 0) c) 0) (I (I (E (Nat.succ 0) c) 0) a)) 0) (I (E (I (E (Nat.succ 0) c) 0) (E (I a (Nat.succ 0)) 0)) 0))
def wB : List Letter := [.a,.c,.s,.i,.b,.z,.i,.s,.i,.z,.s,.s,.i,.z,.i,.s,.c,.s]
def rB (a b c : Nat) := (I (I (E (E a c) (I (E b (Nat.succ 0)) 0)) (Nat.succ 0)) c)
def wC : List Letter := [.c,.b,.i,.z,.s,.i,.s,.c,.s,.i,.b,.s,.a,.c,.s,.i,.b,.s,.c,.b,.i,.z,.s,.i,.s,.c,.s,.i,.b,.s,.a,.c,.s,.i,.b,.s,.s,.i,.s,.i,.z,.i,.s,.s]
def rC (a b c : Nat) := (I (I (E (I c (E (Nat.succ b) 0)) c) b) (I (E (I (E a c) b) (E (I (E (I c (E (Nat.succ b) 0)) c) b) (I (E a c) b))) (Nat.succ 0)))
def wD : List Letter := [.z,.i,.c,.s,.i,.z,.s,.z,.i,.z,.c,.s,.i,.z,.s,.i,.s,.i,.z,.s,.c,.s,.i,.z,.s,.s]
def rD (_a _b c : Nat) := (I (I (E (Nat.succ 0) c) 0) (I (E (I (E (Nat.succ 0) (E (E 0 c) 0)) 0) c) 0))
def wE : List Letter := [.c,.a,.s,.b,.a,.s,.b,.c,.s,.s,.i,.s,.i]
def rE (a b c : Nat) := (E (I c a) (E (I b a) (I b c)))
def wF : List Letter := [.b,.c,.a,.s,.s,.i,.z,.s,.b,.c,.s,.i,.z,.s,.s,.i,.b,.c,.a,.s,.c,.s,.i,.s,.i,.z,.s,.s]
def rF (a b c : Nat) := (I (E (I (E b (I c a)) 0) (I (E b c) 0)) (I (E b (E (I c a) c)) 0))
def wG : List Letter := [.b,.c,.s,.a,.a,.b,.c,.s,.i,.s,.i,.z,.i,.s,.s,.s,.i]
def rG (a b c : Nat) := (E (I b c) (I a (I (E a (E b c)) (Nat.succ 0))))
def wH : List Letter := [.b,.c,.a,.s,.s,.b,.c,.s,.a,.s,.s]
def rH (a b c : Nat) := (I (I b (I c a)) (I (I b c) a))
def wI : List Letter := [.b,.c,.s,.a,.z,.b,.i,.s,.s,.a,.c,.s,.i,.s,.s,.i]
def rI (a b c : Nat) := (E (I b c) (I (I a (I 0 (Nat.succ b))) (E a c)))
def wJ : List Letter := [.z,.i,.c,.s,.i,.z,.s,.c,.s,.i,.z,.s,.b,.z,.i,.c,.s,.i,.z,.s,.c,.s,.i,.z,.s,.z,.i,.c,.s,.i,.z,.s,.s,.i,.s,.i,.z,.i,.s,.s]
def rJ (_a b c : Nat) := (I (I (E (I (E (Nat.succ 0) c) 0) c) 0) (I (E b (E (I (E (I (E (Nat.succ 0) c) 0) c) 0) (I (E (Nat.succ 0) c) 0))) (Nat.succ 0)))
def wY : List Letter := [.b,.a,.c,.s,.i,.s,.b,.a,.s,.b,.c,.s,.s,.i,.s]
def rY (a b c : Nat) := (I (I b (E a c)) (E (I b a) (I b c)))
def wP : List Letter := [.a,.b,.s,.a,.c,.s,.i,.s,.i,.z,.i,.s,.c,.b,.s,.c,.a,.s,.i,.s,.i,.z,.i,.s,.s]
def rP (a b c : Nat) := (I (I (E (I a b) (E a c)) (Nat.succ 0)) (I (E (I c b) (E c a)) (Nat.succ 0)))
def word := wA ++ wB ++ wC ++ wD ++ wE ++ wF ++ wG ++ wH ++ wI ++ wJ ++ wY ++ wP
def chunk (a b c : Nat) := [rY a b c,rJ a b c,rI a b c,rH a b c,rG a b c,rF a b c,rE a b c,rD a b c,rC a b c,rB a b c,rA a b c]
theorem len : word.length = 292 := by decide
theorem literal (a b c t stk q) :
 word.foldl (inst a c) ⟨t,stack stk,b,q⟩ =
 ⟨rP a b c,stack (chunk a b c ++ t::stk),b,q⟩ := by
 simp only [word,wA,wB,wC,wD,wE,wF,wG,wH,wI,wJ,wY,wP,rA,rB,rC,rD,rE,rF,rG,rH,rI,rJ,rY,rP,List.foldl_append,List.foldl_cons,List.foldl_nil,
   inst,F.push,CountUp.unpair_pair,chunk]
 rfl
theorem dropped (b c) : c ≠ E (rP 0 b c) b :=
 Loose.compare _ _ _ (bigl _ _ _ (bigl _ _ _ (termB _ _ _ (bigr _ _ _ (termB _ _ _ (bigr _ _ _ (Nat.le_refl _)))))))
def kept (a b c : Nat) :=
 if a=0 then chunk a b c else rP a b c :: chunk a b c
inductive Generated : Nat → Prop
| zero : Generated 0
| row (a b c n) (p : 0<c) (q : n ∈ kept a b c) : Generated n
| det {u v} : Generated (E u v) → Generated u → Generated v

end Gate42
