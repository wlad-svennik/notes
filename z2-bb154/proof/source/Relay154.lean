import Local
namespace Z154
open Unary
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

/-- On entry to state 153 the cell on the right records the caller.
    A 1 selects the header. A 0 selects the program fragment. Each path
    leaves both bits intact and moves one cell to the left overall. -/
theorem shared_153 (l r : Bits) :
    Unary.run 5 (rt 153 l (i (i r))) = lt 60 l (i (i r)) ∧
    Unary.run 3 (rt 153 l (z (i r))) = lt 78 l (z (i r)) ∧
    Unary.run 3 (rt 153 l (i (z r))) = lt 62 l (i (z r)) ∧
    Unary.run 3 (rt 153 l (z (z r))) = lt 71 l (z (z r)) :=
  by
    have s61_1 (x y : Bits) : step (rt 61 x (i y)) = rt 73 (i x) y := by
      have k : code 61 true = 295 := by decide +kernel
      rw [atCell _ _ _ _ (by decide), k]
      rfl
    have s71_1 (x y : Bits) : step (rt 71 x (i y)) = lt 62 x (i y) := by
      have k : code 71 true = 249 := by decide +kernel
      rw [atCell _ _ _ _ (by decide), k]
      rfl
    have s72_1 (x y : Bits) : step (rt 72 x (i y)) = lt 60 x (i y) := by
      have k : code 72 true = 241 := by decide +kernel
      rw [atCell _ _ _ _ (by decide), k]
      rfl
    have s73_1 (x y : Bits) : step (rt 73 x (i y)) = lt 72 x (i y) := by
      have k : code 73 true = 289 := by decide +kernel
      rw [atCell _ _ _ _ (by decide), k]
      rfl
    have s78_0 (x y : Bits) : step (rt 78 x (z y)) = lt 71 x (z y) := by
      have k : code 78 false = 284 := by decide +kernel
      rw [atCell _ _ _ _ (by decide), k]
      rfl
    have s78_1 (x y : Bits) : step (rt 78 x (i y)) = lt 61 x (i y) := by
      have k : code 78 true = 245 := by decide +kernel
      rw [atCell _ _ _ _ (by decide), k]
      rfl
    have s98_0 (x y : Bits) : step (rt 98 x (z y)) = lt 78 x (z y) := by
      have k : code 98 false = 312 := by decide +kernel
      rw [atCell _ _ _ _ (by decide), k]
      rfl
    have s140_0 (x y : Bits) : step (rt 140 x (z y)) = lt 71 x (z y) := by
      have k : code 140 false = 284 := by decide +kernel
      rw [atCell _ _ _ _ (by decide), k]
      rfl
    have s141_0 (x y : Bits) : step (rt 141 x (z y)) = lt 140 x (z y) := by
      have k : code 141 false = 560 := by decide +kernel
      rw [atCell _ _ _ _ (by decide), k]
      rfl
    have s141_1 (x y : Bits) : step (rt 141 x (i y)) = lt 98 x (i y) := by
      have k : code 141 true = 393 := by decide +kernel
      rw [atCell _ _ _ _ (by decide), k]
      rfl
    have s153_0 (x y : Bits) : step (rt 153 x (z y)) = rt 141 (z x) y := by
      have k : code 153 false = 566 := by decide +kernel
      rw [atCell _ _ _ _ (by decide), k]
      rfl
    have s153_1 (x y : Bits) : step (rt 153 x (i y)) = rt 78 (i x) y := by
      have k : code 153 true = 315 := by decide +kernel
      rw [atCell _ _ _ _ (by decide), k]
      rfl
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [Unary.run, lt_i, lt_z, s61_1, s71_1, s72_1, s73_1, s78_0, s78_1, s98_0, s140_0, s141_0, s141_1, s153_0, s153_1]

#print axioms shared_153
end Z154
