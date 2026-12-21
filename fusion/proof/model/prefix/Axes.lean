import Points

/- Z₂ and ZF use the prefix order. The key comes before the payload. -/
namespace Axis
open Points
abbrev duo := pair
abbrev forkName := pr
theorem forkPos (i j) : 0 < forkName i j := prpos _ _
theorem forkLaw {i j} (hi : 0<i) (_hj : 0<j) (x) :
    act (forkName i j) x = duo (act i x) (act j x) := forkAction hi j x
theorem first (x y) : act (H ident) (duo x y) = x := leftPair x y
theorem second : ∃ i, 0<i ∧ ∀ x y, act i (duo x y) = y := by
  obtain ⟨i,h,e⟩ := rightName
  exact ⟨i,h,fun x y => (e _).trans (rightPair x y)⟩
abbrev args {A B : Type} (f : A → A → B) (x y : A) := f x y
end Axis
