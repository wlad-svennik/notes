import Cascade
import Emitter
namespace Cascade
open CountUp (Letter stack pair F I E inst unpair_pair)
local infixl:70 " ⋆ " => ap
theorem a_eq (x y : Nat) : ap x y = I y x := by
  unfold ap I pair
  have p : ∀ n, 2 * (n*(n+1)/2) = n*(n+1) := by
    intro n
    have q : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
    rcases q with q | q
    · generalize h : n/2 = d at q
      rw [q, Nat.mul_assoc 2 d]
      omega
    · generalize h : n/2 = d at q
      rw [q,show 2*d+1+1=2*(d+1) by omega,Nat.mul_comm (2*d+1),Nat.mul_assoc 2]
      omega
  have := p (x+y)
  omega

theorem h_eq (x y : Nat) : h x y = E x y := by unfold h E; rw [a_eq]

def word0 : List Letter := [.b,.b,.c,.c,.z,.s,.i,.s,.s,.s,.i]
def word1 : List Letter := [.b,.c,.s,.i,.b,.f,.a,.s,.c,.z,.s,.i,.b,.s,.s,.c,.a,.b,.z,.i,.s,.s,.s,.s,.i,.s]
def word2 : List Letter := [.b,.a,.s,.b,.c,.s,.i,.b,.s,.b,.c,.s,.i,.c,.s,.z,.s,.i,.s,.s,.c,.a,.s,.b,.c,.z,.s,.i,.s,.s,.s,.i]
def word3 : List Letter := [.b,.c,.s,.i,.a,.b,.f,.s,.b,.a,.c,.s,.z,.s,.i,.z,.s,.s,.s,.i,.s]
def word4 : List Letter := [.b,.a,.s,.i,.c,.a,.s,.i,.b,.c,.s,.i,.s,.s]

def word := word0 ++ word1 ++ word2 ++ word3 ++ word4
theorem length : word.length = 104 := by decide
def L (c b a : Nat) := E (look c a ⋆ (b ⋆ a)) (T c a ⋆ (b ⋆ c))
def D (c b : Nat) := E b (T c c ⋆ b)
def lift (c b t a : Nat) := I (E b c) (E (b ⋆ a) (K (c ⋆ a) ⋆ t))
def G (c b t a : Nat) := I (E b c) (E (t ⋆ H c ⋆ (a ⋆ b)) (1 ⋆ t ⋆ a ⋆ c))
def X (c b a : Nat) := I (E b a) (I (E c a) (E b c))
def chunk (a c b d e : Nat) :=
 [lift c (b+d) (b+d+e) a,L c a (b+d),G c b (b+d) a,D c b]
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem literal (a c top stk b d e w) :
    word.foldl (inst a c) ⟨top,stack stk,b,pair d (pair e w)⟩ =
    ⟨X c (b+d+e) a, stack (chunk a c b d e ++ top::stk),b+d+e,w⟩ := by
  simp only [word,word0,word1,word2,word3,word4,List.foldl_append,
    List.foldl_cons,List.foldl_nil,inst,F.push,unpair_pair,chunk,X,D,G,L,K,H,T,look,lift,h_eq,a_eq]
  rfl
theorem dropped (c b : Nat) : c ≠ I (X c b 0) b := by
  have p := CountUp.le_left (X c b 0) b
  have q := CountUp.le_right (E b 0) (I (E c 0) (E b c))
  have u := CountUp.le_right (E c 0) (E b c)
  have z := CountUp.le_right b c
  unfold X at *
  unfold E at *
  omega
#print axioms literal
#print axioms dropped
end Cascade
