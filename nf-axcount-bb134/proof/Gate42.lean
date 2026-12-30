import Weak143
namespace Gate42
open CountUp (I E Letter stack inst F)
open Weak (Raw finite)
open Loose (Model real reject bigl bigr termB Pos sig)
open Tiny (ev atom arrow)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def wL : List Letter := [.z,.c,.s,.i,.b,.s,.a,.b,.s,.s,.z,.c,.z,.c,.s,.i,.b,.s,.a,.s,.i,.s,.s,.i,.b,.z,.c,.s,.i,.b,.s,.a,.s,.i,.s,.s,.a,.c,.s,.s,.s]
def rL (a b c : Nat) := (I (I (I (E 0 c) b) (I a b)) (I (I (E 0 (I c (E (I (E 0 c) b) a))) (I b (E (I (E 0 c) b) a))) (I a c)))
def wF : List Letter := [.a,.b,.s,.a,.c,.s,.b,.c,.s,.s,.s,.i]
def rF (a b c : Nat) := (E (I a b) (I (I a c) (I b c)))
def wU : List Letter := [.z,.i,.z,.i,.b,.s,.s,.z,.s,.z,.i,.b,.s,.s]
def rU (_a b _c : Nat) := (I (I (I 1 (I 1 b)) 0) (I 1 b))
def wK : List Letter := [.z,.z,.c,.s,.i,.s,.a,.s,.c,.s]
def rK (a _b c : Nat) := (I (I (I 0 (E 0 c)) a) c)
def wD : List Letter := [.b,.c,.s,.z,.c,.s,.i,.b,.s,.a,.s,.a,.s,.s,.i]
def rD (a b c : Nat) := (E (I b c) (I (I (I (E 0 c) b) a) a))
def wG : List Letter := [.z,.i,.z,.s,.b,.c,.s,.s,.a,.s,.c,.s,.b,.c,.s,.z,.c,.s,.i,.s,.a,.c,.s,.s,.s]
def rG (a b c : Nat) := I (I (I (I (I 1 0) (I b c)) a) c) (I (I (I b c) (E 0 c)) (I a c))
def wX : List Letter := [.a,.b,.s,.a,.c,.s,.b,.c,.s,.s,.i,.s,.i]
def rX (a b c : Nat) := (E (I a b) (E (I a c) (I b c)))
def word := wL ++ wG ++ wU ++ wK ++ wD ++ wF ++ wX
def chunk (a b c : Nat) := [rF a b c,rD a b c,rK a b c,rU a b c,rG a b c,rL a b c]
theorem len : word.length = 130 := by decide
theorem literal (a b c t stk q) :
 word.foldl (inst a c) ⟨t,stack stk,b,q⟩ =
 ⟨rX a b c,stack (chunk a b c ++ t::stk),b,q⟩ := by
 simp only [word,wL,wF,wU,wK,wD,wG,wX,rL,rF,rU,rK,rD,rG,rX,List.foldl_append,List.foldl_cons,List.foldl_nil,
   inst,F.push,CountUp.unpair_pair,chunk]
 rfl
theorem dropped (b c) : c ≠ E (rX 0 b c) b :=
 Loose.compare _ _ _ (termB _ _ _ (bigr _ _ _ (termB _ _ _ (bigl _ _ _ (bigr _ _ _ (Nat.le_refl _))))))
def kept (a b c : Nat) :=
 if a=0 then chunk a b c else rX a b c :: chunk a b c
inductive Generated : Nat → Prop
| zero : Generated 0
| row (a b c n) (p : 0<c) (q : n ∈ kept a b c) : Generated n
| det {u v} : Generated (E u v) → Generated u → Generated v

end Gate42
