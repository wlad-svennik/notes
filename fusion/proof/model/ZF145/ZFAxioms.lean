import ZFSyntax

namespace ZF150
open Formula
universe u
variable {V : Type u}

/-- One-sorted membership with actual equality. The two schemas quantify over
object-language formulas and assignments of arbitrary set parameters. -/
structure Laws (r : V → V → Prop) : Prop where
  ext : ∀ a b, (∀ x, r x a ↔ r x b) → a = b
  empty : ∃ a, ∀ x, ¬ r x a
  pair : ∀ a b, ∃ w, ∀ x, r x w ↔ x=a ∨ x=b
  union : ∀ a, ∃ w, ∀ x, r x w ↔ ∃ y, r y a ∧ r x y
  power : ∀ a, ∃ w, ∀ x, r x w ↔ ∀ t, r t x → r t a
  infinity : ∃ w, (∃ z, r z w ∧ ∀ x, ¬ r x z) ∧
    ∀ x, r x w → ∃ y, r y w ∧ ∀ t, r t y ↔ r t x ∨ t=x
  foundation : ∀ a, (∃ x, r x a) → ∃ x, r x a ∧ ∀ y, r y x → ¬ r y a
  separation : ∀ a p (ρ : Nat → V), ∃ w, ∀ x, r x w ↔ r x a ∧ holds r (push x ρ) p
  replacement : ∀ a p (ρ : Nat → V),
    (∀ x, r x a → ∀ y z, (holds r (push y (push x ρ)) p ∧ holds r (push z (push x ρ)) p) → y=z) →
    ∃ w, ∀ y, r y w ↔ ∃ x, r x a ∧ holds r (push y (push x ρ)) p

variable (r : V → V → Prop)
theorem sat_ex (ρ : Nat → V) (p) :
    holds r ρ (ex p) ↔ ∃ x, holds r (push x ρ) p := by
  simp [ex,neg,holds]
theorem sat_both (ρ : Nat → V) (p q) :
    holds r ρ (both p q) ↔ holds r ρ p ∧ holds r ρ q := by
  simp [both,neg,holds]
theorem sat_iff (ρ : Nat → V) (p q) :
    holds r ρ (iffF p q) ↔ (holds r ρ p ↔ holds r ρ q) := by
  rw [iffF,sat_both,holds,holds]
  exact Iff.intro (fun h => ⟨h.1,h.2⟩) (fun h => ⟨h.mp,h.mpr⟩)
theorem sat_either (ρ : Nat → V) (p q) :
    holds r ρ (either p q) ↔ holds r ρ p ∨ holds r ρ q := by
  rw [either,neg,holds,holds,holds]
  exact ⟨fun f => Classical.or_iff_not_imp_left.mpr f,fun h n => h.resolve_left n⟩
theorem sat_neg (ρ : Nat → V) (p) :
    holds r ρ (neg p) ↔ ¬ holds r ρ p := by rfl

theorem one_param (x y : V) (ρ) (p) :
    holds r (push x (push y ρ)) (rename (up Nat.succ) p) ↔ holds r (push x ρ) p := by
  rw [rename_holds]
  have e : (fun i => push x (push y ρ) (up Nat.succ i)) = push x ρ := by
    funext i; cases i <;> rfl
  rw [e]
theorem two_params (x y z : V) (ρ) (p i j) :
    holds r (push x (push y (push z ρ))) (use2 p i j) ↔
    holds r (push (push x (push y (push z ρ)) i)
      (push (push x (push y (push z ρ)) j) ρ)) p := by
  rw [use2,rename_holds]
  apply Iff.of_eq
  apply congrArg (fun σ => holds r σ p)
  funext k
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

theorem axioms {r : V → V → Prop} (m : Laws r) : ∀ p, Axiom p → ∀ ρ, holds r ρ p := by
  intro p a ρ
  cases a <;> simp only [holds,sat_ex,sat_both,sat_neg,sat_iff,sat_either,
    emptyAt,successor,functional,rangeSet,one_param,two_params,push]
  · exact m.ext _ _
  · exact m.empty
  · exact m.pair _ _
  · exact m.union _
  · exact m.power _
  · exact m.infinity
  · exact m.foundation _
  · exact m.separation _ _ _
  · exact m.replacement _ _ _

theorem no_refutation {r : V → V → Prop} (m : Laws r) : ¬ Inconsistent := by
  intro h
  obtain ⟨z,_⟩ := m.empty
  exact sound r (axioms m) h (fun _ => z)

#print axioms no_refutation
end ZF150
