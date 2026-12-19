import Weak143
namespace Gate42
open CountUp (I E Letter stack inst F)
open Weak (Raw finite)
open Loose (Model real reject bigl bigr termB Pos sig)
open Tiny (ev atom arrow)
set_option maxRecDepth 32000
set_option maxHeartbeats 9000000
def wA : List Letter := [.z,.c,.b,.s,.i,.s,.z,.c,.s,.z,.b,.s,.s,.i,.s]
def rA (_a b c : Nat) := (I (I 0 (E c b)) (E (I 0 c) (I 0 b)))
def wB : List Letter := [.z,.i,.c,.b,.s,.i,.a,.b,.s,.s,.i,.s,.z,.i,.c,.b,.s,.i,.a,.c,.s,.s,.i,.s,.s]
def rB (a b c : Nat) := (I (I 1 (E (E c b) (I a b))) (I 1 (E (E c b) (I a c))))
def wC : List Letter := [.b,.c,.s,.a,.b,.s,.a,.c,.s,.s,.s,.i]
def rC (a b c : Nat) := (E (I b c) (I (I a b) (I a c)))
def wD : List Letter := [.c,.z,.z,.z,.i,.s,.s,.i,.c,.b,.s,.i,.s,.s]
def rD (_a b c : Nat) := (I c (I (E 0 (I 0 1)) (E c b)))
def wE : List Letter := [.z,.i,.z,.z,.i,.s,.s]
def rE (_a _b _c : Nat) := (I 1 (I 0 1))
def wF : List Letter := [.c,.a,.s,.i,.b,.s,.c,.b,.s,.a,.b,.s,.s,.i,.s]
def rF (a b c : Nat) := (I (I (E c a) b) (E (I c b) (I a b)))
def wG : List Letter := [.c,.a,.s,.c,.b,.s,.a,.b,.s,.s,.i,.s,.i]
def rG (a b c : Nat) := (E (I c a) (E (I c b) (I a b)))
def wH : List Letter := [.a,.z,.i,.c,.c,.s,.i,.a,.s,.i,.s,.s]
def rH (a _b c : Nat) := (I a (I 1 (E (E c c) a)))
def wI : List Letter := [.z,.c,.z,.s,.s,.i,.b,.s,.c,.b,.s,.i,.s]
def rI (_a b c : Nat) := (I (I (E 0 (I c 0)) b) (E c b))
def wJ : List Letter := [.z,.a,.z,.s,.i,.s,.i,.c,.s,.z,.a,.c,.z,.a,.c,.s,.s,.i,.s,.i,.s,.s,.s]
def rJ (a _b c : Nat) := (I (I (E 0 (E a 0)) c) (I 0 (I a (E c (E 0 (I a c))))))
def wK : List Letter := [.a,.b,.c,.s,.s,.a,.b,.s,.c,.s,.s]
def rK (a b c : Nat) := (I (I a (I b c)) (I (I a b) c))
def wL : List Letter := [.a,.z,.c,.s,.s,.z,.i,.z,.a,.z,.s,.i,.s,.i,.z,.c,.s,.s,.i,.s,.s]
def rL (a _b c : Nat) := (I (I a (I 0 c)) (I 1 (E (E 0 (E a 0)) (I 0 c))))
def wM : List Letter := [.z,.z,.i,.z,.a,.z,.s,.i,.s,.i,.c,.s,.z,.s,.i,.a,.c,.b,.s,.i,.s,.s,.i,.s,.s]
def rM (a b c : Nat) := (I 0 (I 1 (E (E (I (E 0 (E a 0)) c) 0) (I a (E c b)))))
def wN : List Letter := [.z,.z,.i,.c,.b,.s,.i,.z,.s,.i,.s,.s]
def rN (_a b c : Nat) := (I 0 (I 1 (E (E c b) 0)))
def wO : List Letter := [.z,.z,.i,.z,.i,.s,.s,.i,.c,.b,.s,.i,.s,.b,.s]
def rO (_a b c : Nat) := (I (I (E 0 (I 1 1)) (E c b)) b)
def wP : List Letter := [.c,.a,.s,.c,.b,.s,.i,.a,.b,.s,.i,.s,.s,.i]
def rP (a b c : Nat) := (E (I c a) (I (E c b) (E a b)))
def word := wA ++ wB ++ wC ++ wD ++ wE ++ wF ++ wG ++ wH ++ wI ++ wJ ++ wK ++ wL ++ wM ++ wN ++ wO ++ wP
def chunk (a b c : Nat) := [rO a b c,rN a b c,rM a b c,rL a b c,rK a b c,rJ a b c,rI a b c,rH a b c,rG a b c,rF a b c,rE a b c,rD a b c,rC a b c,rB a b c,rA a b c]
theorem len : word.length = 247 := by decide
theorem literal (a b c t stk q) :
 word.foldl (inst a c) ⟨t,stack stk,b,q⟩ =
 ⟨rP a b c,stack (chunk a b c ++ t::stk),b,q⟩ := by
 simp only [word,wA,wB,wC,wD,wE,wF,wG,wH,wI,wJ,wK,wL,wM,wN,wO,wP,rA,rB,rC,rD,rE,rF,rG,rH,rI,rJ,rK,rL,rM,rN,rO,rP,List.foldl_append,List.foldl_cons,List.foldl_nil,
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
