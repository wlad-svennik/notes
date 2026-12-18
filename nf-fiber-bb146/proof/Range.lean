import Image
namespace Wall

def Span (g : Graph) (start n : Nat) : Prop :=
  ∀ j, j < n → row g (start+j) = true

theorem span {g : Graph} {s n : Nat} (e : chunk g s n = true) : Span g s n := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [chunk, Bool.and_eq_true] at e
    intro j hj
    by_cases hj' : j=n
    · subst j;exact e.1
    · exact ih e.2 j (by omega)

theorem glue {g : Graph} {s m n : Nat} (a : Span g s m) (b : Span g (s+m) n) :
    Span g s (m+n) := by
  intro j hj
  by_cases h : j<m
  · exact a j h
  · have e := b (j-m) (by omega)
    rw [show s+m+(j-m)=s+j by omega] at e
    exact e

theorem full {g : Graph} (h : Span g 0 g.halt) : Closed g := by
  intro pc hpc
  simpa using h pc hpc
#print axioms span
#print axioms glue
end Wall
