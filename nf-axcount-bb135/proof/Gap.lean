import Std

/- Standalone draft of the range argument for g = F F.
   This script is separate from the generated physical simulation.
   In the notation of Lower.md write f x = F x and r x = x J.
   The variable k denotes K e. -/
namespace SelfApplication

theorem gap {V : Type} (f r : V → V) (F k e J : V)
    (cancel : ∀ x, r (f (f x)) = f x)
    (start : r (f F) = k) (second : r k = e)
    (third : r e = J) (fixed : r J = J) (ne : e ≠ J) :
    ∃ t, (∃ v, f v = t) ∧ ∀ x, (∃ a, f a = x) → f x ≠ t := by
  apply Classical.byContradiction
  intro nogap
  let D : V → Prop := fun x => ∃ a, f a = x
  have prev (u : V) (hu : D u) : D (r u) ∧ f (r u) = u := by
    have h : ∃ x, D x ∧ f x = u := by
      apply Classical.byContradiction
      intro none
      exact nogap ⟨u, hu, fun x hx he => none ⟨x, hx, he⟩⟩
    obtain ⟨x, hx, eq⟩ := h
    obtain ⟨a, ha⟩ := hx
    have back : r u = x := by
      rw [← eq, ← ha]
      exact cancel a
    rw [back]
    exact ⟨⟨a, ha⟩, eq⟩
  have hk := (prev (f F) ⟨F, rfl⟩).1
  rw [start] at hk
  have he := (prev k hk).1
  rw [second] at he
  have hj := (prev e he).1
  rw [third] at hj
  exact ne ((prev e he).2.symm.trans
    ((congrArg f (third.trans fixed.symm)).trans (prev J hj).2))

#print axioms gap
end SelfApplication
