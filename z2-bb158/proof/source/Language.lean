import Std
/-!
Two independent de Bruijn stacks, one for numbers, one for sets.
Function graphs on variables suffice, since nested terms can be flattened
using existential quantifiers. Set equality abbreviates equal membership.
Both sorts may be nonstandard. Set codes need not be unique.
-/
namespace Second
inductive Fm
 | eq (i j : Nat)
 | zero (i : Nat)
 | succ (i j : Nat)
 | add (i j k : Nat)
 | mul (i j k : Nat)
 | mem (i j : Nat)
 | neg (p : Fm)
 | and (p q : Fm)
 | allN (p : Fm)
 | allS (p : Fm)
 deriving DecidableEq, Repr

def push {A : Type} (a : A) (r : Nat → A) : Nat → A
 | 0 => a
 | i+1 => r i
structure Structure where
 N : Type
 S : Type
 z : N
 s : N → N
 add : N → N → N
 mul : N → N → N
 mem : N → S → Prop

namespace Structure
variable (m : Structure)
def holds : Fm → (Nat → m.N) → (Nat → m.S) → Prop
 | .eq i j, v, _ => v i = v j
 | .zero i, v, _ => v i = m.z
 | .succ i j, v, _ => m.s (v i) = v j
 | .add i j k, v, _ => m.add (v i) (v j) = v k
 | .mul i j k, v, _ => m.mul (v i) (v j) = v k
 | .mem i j, v, t => m.mem (v i) (t j)
 | .neg p, v, t => ¬holds p v t
 | .and p q, v, t => holds p v t ∧ holds q v t
 | .allN p, v, t => ∀ x, holds p (push x v) t
 | .allS p, v, t => ∀ X, holds p v (push X t)

structure Z2 : Prop where
 inhabited : Nonempty m.S
 ne : ∀ n, m.s n ≠ m.z
 inj : ∀ a b, m.s a = m.s b → a = b
 add0 : ∀ a, m.add a m.z = a
 addS : ∀ a b, m.add a (m.s b) = m.s (m.add a b)
 mul0 : ∀ a, m.mul a m.z = m.z
 mulS : ∀ a b, m.mul a (m.s b) = m.add (m.mul a b) a
 induction : ∀ X, m.mem m.z X → (∀ n, m.mem n X → m.mem (m.s n) X) → ∀ n, m.mem n X
 comprehension : ∀ p v t, ∃ X, ∀ x, m.mem x X ↔ m.holds p (push x v) t

end Structure
end Second
