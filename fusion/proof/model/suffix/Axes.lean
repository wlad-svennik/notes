import Points

/- PA's key is on the right. Flip the two inputs for tuple coding, but
   keep readT in its original order, including on the reserved names. -/
namespace Axis
open Points
abbrev duo (x y : Point) := pair y x
abbrev forkName (i j : Nat) := pr j i
theorem forkPos (i j) : 0 < forkName i j := prpos _ _
theorem forkLaw {i j} (_hi : 0<i) (hj : 0<j) (x) :
    act (forkName i j) x = duo (act i x) (act j x) := forkAction hj i x
theorem first (x y) : act (H ident) (duo x y) = x := rightPair y x
theorem second : ∃ i, 0<i ∧ ∀ x y, act i (duo x y) = y := by
  obtain ⟨i,h,e⟩ := leftName
  exact ⟨i,h,fun x y => (e _).trans (leftPair y x)⟩
abbrev args {A B : Type} (f : A → A → B) (x y : A) := f y x
end Axis
