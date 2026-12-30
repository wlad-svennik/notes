import Weak143
namespace Gate42
open CountUp (I E Letter stack inst F)
open Weak (Raw finite)
open Loose (Model real reject bigl bigr termB Pos sig)
open Tiny (ev atom arrow)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def wK : List Letter := [.z,.z,.c,.s,.i,.s,.a,.s,.c,.s]
def rK (a _b c : Nat) := (I (I (I 0 (E 0 c)) a) c)
def wD : List Letter := [.b,.c,.s,.z,.c,.s,.i,.b,.s,.a,.s,.a,.s,.s,.i]
def rD (a b c : Nat) := (E (I b c) (I (I (I (E 0 c) b) a) a))
def wL : List Letter := [.z,.c,.c,.c,.b,.s,.s,.i,.s,.s,.i,.b,.c,.c,.b,.s,.s,.i,.s,.s,.a,.b,.s,.s,.z,.c,.s,.i,.b,.s,.a,.c,.s,.s,.s]
def rL (a b c : Nat) := (I (I (I (E 0 (I c (E c (I c b)))) (I b (E c (I c b)))) (I a b)) (I (I (E 0 c) b) (I a c)))
def wX : List Letter := [.a,.b,.s,.a,.c,.s,.b,.c,.s,.s,.i,.s,.i]
def rX (a b c : Nat) := (E (I a b) (E (I a c) (I b c)))
def wG : List Letter := [.z,.i,.b,.s,.a,.s,.c,.s,.b,.z,.c,.s,.i,.s,.a,.c,.s,.s,.s]
def rG (a b c : Nat) := (I (I (I (I 1 b) a) c) (I (I b (E 0 c)) (I a c)))
def wF : List Letter := [.a,.b,.s,.a,.c,.s,.b,.c,.s,.s,.s,.i]
def rF (a b c : Nat) := (E (I a b) (I (I a c) (I b c)))
def wS : List Letter := [.z,.c,.c,.z,.s,.i,.z,.s,.s,.s,.i,.c,.z,.c,.b,.s,.s,.i,.s,.s,.c,.b,.s,.s,.c,.z,.s,.i,.z,.c,.b,.s,.s,.i,.s,.s]
def rS (_a b c : Nat) :=
 I (I (I (E 0 (I c (I (E c 0) 0))) (I c (E 0 (I c b)))) (I c b)) (I (E c 0) (E 0 (I c b)))
def word := wG ++ wX ++ wK ++ wD ++ wL ++ wF ++ wS
def actual (a b c : Nat) := [rF a b c,rL a b c,rD a b c,rK a b c,rX a b c,rG a b c]
def chunk (a b c : Nat) := [rF a b c,rG a b c,rX a b c,rL a b c,rD a b c,rK a b c]
theorem len : word.length = 140 := by decide
theorem literal (a b c t stk q) :
 word.foldl (inst a c) ⟨t,stack stk,b,q⟩ =
 ⟨rS a b c,stack (actual a b c ++ t::stk),b,q⟩ := by
 simp only [word,wK,wD,wL,wX,wG,wF,wS,rK,rD,rL,rX,rG,rF,rS,List.foldl_append,List.foldl_cons,List.foldl_nil,
   inst,F.push,CountUp.unpair_pair,actual]
 rfl
theorem permuted (a b c n) : n ∈ actual a b c ↔ n ∈ chunk a b c := by
  simp only [actual,chunk,List.mem_cons,List.not_mem_nil,or_false]
  simp only [or_comm,or_assoc,or_left_comm]
theorem dropped (b c) : c ≠ E (rS 0 b c) b := by
 apply Loose.compare
 unfold rS
 exact bigl _ _ _ (bigr _ _ _ (bigl _ _ _ (Nat.le_refl _)))
def kept (a b c : Nat) :=
 if a=0 then chunk a b c else rS a b c :: chunk a b c
inductive Generated : Nat → Prop
| zero : Generated 0
| row (a b c n) (p : 0<c) (q : n ∈ kept a b c) : Generated n
| det {u v} : Generated (E u v) → Generated u → Generated v

end Gate42
