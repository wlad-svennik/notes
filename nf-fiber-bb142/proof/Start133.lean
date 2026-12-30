import Port133

namespace Port133
open CountUp (pair E stack unpair_pair)
open Gate42 (rF rS)
open Shared (chunk)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

-- All blocks prepend six stored rows and a saved top. The last
-- block's rF is exposed by the gate's nip, leaving this explicit list.
def batchRows (h p t : Nat) (l : List Nat) : Nat → List Nat
 | 0 => (chunk 0 p (h+1)).tail ++ t::l
 | k+1 => batchRows (h+1) p (rS (k+1) p (h+1)) (chunk (k+1) p (h+1) ++ t::l) k

theorem execute_rows (h p t w : Nat) (l : List Nat) (k : Nat) :
    execute h ⟨t,stack l,p,w⟩ k =
    ⟨rS 0 p (h+k+1),stack (rF 0 p (h+k+1) :: batchRows h p t l k),p,w⟩ := by
  induction k generalizing h t l with
  | zero => rw [execute,Shared.literal]; rfl
  | succ k ih =>
    rw [execute,Shared.literal,batchRows,show h+(k+1)+1=h+1+k+1 by omega]
    exact ih _ _ _

theorem append_pos (a b : List Nat) (h : 0 < stack b) : 0 < stack (a++b) := by
  induction a with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.cons_append,stack,pair]
    exact Nat.add_pos_right _ ih

theorem batch_pos (h p t : Nat) (l : List Nat) (k : Nat) (e : 0 < stack l) :
    0 < stack (batchRows h p t l k) := by
  induction k generalizing h t l with
  | zero =>
    rw [batchRows]
    exact append_pos _ _ (Nat.add_pos_right _ e)
  | succ k ih =>
    rw [batchRows]
    exact ih _ _ _ (append_pos _ _ (Nat.add_pos_right _ e))

def tail133 : List Nat := [5,1,1]
def raw133 : List Nat := batchRows 30 0 (E 0 30) tail133 9

theorem code49 : stack tail133 = 49 := by decide +kernel
theorem initial_eq : initial = ⟨rS 0 0 40,stack (rF 0 0 40 :: raw133),0,0⟩ := by
  rw [initial,← code49,execute_rows]
  rfl

theorem after_eq : after = ⟨0,stack raw133,rF 0 0 40,0⟩ := by
  simp only [after,pop,initial_eq,stack,unpair_pair]

theorem alive : 0 < after.l := by
  rw [after_eq]
  exact batch_pos 30 0 (E 0 30) tail133 9 (by rw [code49]; decide)

#print axioms execute_rows
#print axioms initial_eq
#print axioms after_eq
#print axioms alive
end Port133
