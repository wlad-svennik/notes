import Blocks
namespace Unary
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

-- true requests increment, false requests test-and-decrement.
def base (inc : Bool) := if inc then 7 else 16
def atSlot (inc : Bool) : Nat → Nat
  | 0 => if inc then 47 else 3
  | k+1 => base inc + k
def selector (inc : Bool) (j : Nat) := base inc + (j+1)
def works (inc : Bool) (v : Nat) : Bool := inc || decide (v ≠ 0)
def after (inc : Bool) (v : Nat) : Nat := if inc then v+1 else v-1
def ret (ok : Bool) := if ok then 25 else 26
def back (ok : Bool) (l r : Bits) := if ok then rt 5 (z l) r else rt 6 l r

theorem rows : ∀ b : Bool, ∀ k : Fin 9,
    base b + k.val ≠ @@STATES@@ ∧
    code (base b + k.val) true = 4 * (base b + k.val) + 1 ∧
    code (base b + k.val) false = 4 * atSlot b k.val := by decide +kernel

theorem moveL (q : Nat) (b : Bool) (l r : Bits) :
    move (4*q + b.toNat) l r = lt q l (b::r) := by
  have h : b.toNat < 2 := by cases b <;> decide
  have d : (4*q+b.toNat)/2%2 ≠ 1 := by omega
  have t : (4*q+b.toNat)/4 = q := by omega
  have w : (4*q+b.toNat)%2 = b.toNat := by omega
  simp only [move,d,↓reduceIte,t,w]
  cases b <;> rfl

theorem selector_scan (inc : Bool) (k : Nat) (h : k < 9) :
    ScanL (base inc+k) := by
  intro l r
  obtain ⟨a,b,_⟩ := rows inc ⟨k,h⟩
  rw [atCell _ _ _ _ a, b]
  exact moveL _ true _ _

theorem one_zero (inc : Bool) (k : Nat) (h : k < 9) (l r : Bits) :
    Go (lt (base inc+k) (z l) r) (lt (atSlot inc k) l (z r)) := by
  apply go 1
  obtain ⟨a,_,c⟩ := rows inc ⟨k,h⟩
  rw [lt_z,run,run,atCell _ _ _ _ a,c]
  exact moveL _ false _ _

theorem return_scan (ok : Bool) : ScanR (ret ok) := by
  have k : ∀ b : Bool, ret b ≠ @@STATES@@ ∧ code (ret b) true = 4 * ret b + 3 := by decide +kernel
  intro l r
  rw [atCell _ _ _ _ (k ok).1, (k ok).2]
  cases ok <;> rfl

theorem selected (inc : Bool) (v : Nat) (vs : List Nat) (r : Bits) :
    Go (lt (atSlot inc 0) (file (v::vs)) r)
        (back (works inc v) (file (after inc v::vs)) r) := by
  cases inc with
  | true => exact grow v vs r
  | false =>
    cases v with
    | zero => exact test_zero vs r
    | succ v => exact shrink v vs r

theorem return_block (ok : Bool) (v : Nat) (l r : Bits) :
    Go (back ok l (flipBlock v r)) (back ok (block v l) r) := by
  cases ok
  · exact unchanged_block _ _ _
  · exact carry_block _ _ _

theorem routed (inc : Bool) (ps : List Nat) (h : ps.length < 8)
    (v : Nat) (vs : List Nat) (r : Bits) :
    Go (lt (atSlot inc ps.length) (file (ps ++ v::vs)) r)
      (back (works inc v) (file (ps ++ after inc v::vs)) r) := by
  induction ps generalizing r with
  | nil => exact selected inc v vs r
  | cons w ps ih =>
    rw [List.length_cons] at h
    have hl : ps.length < 9 := by omega
    rw [List.length_cons,atSlot,List.cons_append,file,block,List.cons_append,file]
    refine (left (selector_scan inc ps.length hl) (w+1) _ _).trans ?_
    refine (one_zero inc ps.length hl _ _).trans ?_
    exact (ih (by omega) (flipBlock w r)).trans (return_block _ _ _ _)

def fixed (xs : List Nat) := z (z (file xs))
def stored (xs : List Nat) (padding : Nat) := rep padding (fixed xs)

theorem enter (inc : Bool) (j : Nat) (h : j < 8) (xs : List Nat) (r : Bits) :
    Go (lt (selector inc j) (fixed xs) r)
        (lt (atSlot inc j) (file xs) (z (z r))) := by
  refine (one_zero inc (j+1) (by omega) _ _).trans ?_
  exact one_zero inc j (by omega) _ _

theorem leave (ok : Bool) (xs : List Nat) (r : Bits) :
    Go (back ok (file xs) (z (z (i r)))) (rt (ret ok) (stored xs ok.toNat) (i r)) := by
  cases ok
  · exact zero_exit _ _
  · exact shifted_exit _ _

theorem rep_add (m n : Nat) (r : Bits) : rep (m+n) r = rep m (rep n r) := by
  induction m with
  | zero => rw [Nat.zero_add,rep]
  | succ m ih => rw [Nat.succ_add,rep,ih,rep]

theorem engine (inc : Bool) (ps : List Nat) (h : ps.length < 8)
    (v : Nat) (vs : List Nat) (padding : Nat) (r : Bits) :
    Go (lt (selector inc ps.length) (stored (ps ++ v::vs) padding) (i r))
      (rt (ret (works inc v))
        (stored (ps ++ after inc v::vs) (padding + (works inc v).toNat)) (i r)) := by
  have sc : ScanL (selector inc ps.length) := selector_scan inc (ps.length+1) (by omega)
  unfold stored
  rw [rep_add]
  refine (left sc padding _ _).trans ?_
  rw [rep_snoc]
  refine (enter inc ps.length h _ _).trans ?_
  refine (routed inc ps h v vs _).trans ?_
  refine (leave _ _ _).trans ?_
  rw [← rep_snoc]
  exact right (return_scan _) padding _ _

#print axioms engine
end Unary
