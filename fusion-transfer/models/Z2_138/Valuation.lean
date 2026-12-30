import Points
import POPWIP

/- A valuation of the names that validates every row and separates 0 from 1
   excludes a halting run. Only equality of values is used. -/
namespace FusionModel
open FusionSequents CountUp Gate42 NFCS.Binary
universe u
variable {X : Type u}

def TrueAt (v : Nat → X) (a : Atom) := v a.1 = v a.2
def Valid (v : Nat → X) (Γ : List Atom) (a : Atom) :=
  (∀ b, b ∈ Γ → TrueAt v b) → TrueAt v a
def Rows (v : Nat → X) :=
  ∀ a b c, 0<c → ∀ Γ r, encode Γ r ∈ kept a b c → Valid v Γ r

theorem validProof {v : Nat → X} (h : Rows v) {Γ a} (d : Proves Γ a) : Valid v Γ a := by
  induction d with
  | start => exact fun _ => rfl
  | row x y z i Δ r j => exact h x y z i Δ r j
  | popwip _ _ p rest =>
    intro g
    apply rest
    intro b i
    rcases List.mem_cons.mp i with rfl|e
    · exact p (by simp)
    · exact g b e

theorem rows_nonhalt {v : Nat → X} (h : Rows v) (ne : v 0 ≠ v 1) :
    ¬ Halts compact ⟨0,0,0⟩ :=
  fun e => ne (validProof h (blank_popwip.mp e) (by simp))
end FusionModel
#print axioms FusionModel.rows_nonhalt
