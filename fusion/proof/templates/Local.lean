import Unary
namespace Unary
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem lt_i (q : Nat) (l r : Bits) : lt q (i l) r = rt q l (i r) := rfl
theorem lt_z (q : Nat) (l r : Bits) : lt q (z l) r = rt q l (z r) := rfl

theorem atCell (q : Nat) (b : Bool) (l r : Bits) (h : q ≠ @@STATES@@) :
    step (rt q l (b::r)) = move (code q b) l r := ite_eq_right h

theorem a2_0 (l r : Bits) :
    step (rt 2 l (z r)) = rt 4 (i l) r := by
  have h : code 2 false = 19 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a2_1 (l r : Bits) :
    step (rt 2 l (i r)) = lt 47 l (z r) := by
  have h : code 2 true = 188 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a3_0 (l r : Bits) :
    step (rt 3 l (z r)) = rt 26 (z l) r := by
  have h : code 3 false = 106 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a3_1 (l r : Bits) :
    step (rt 3 l (i r)) = lt 4 l (i r) := by
  have h : code 3 true = 17 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a4_0 (l r : Bits) :
    step (rt 4 l (z r)) = rt 6 (z l) r := by
  have h : code 4 false = 26 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a4_1 (l r : Bits) :
    step (rt 4 l (i r)) = rt 5 (z l) r := by
  have h : code 4 true = 22 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a5_0 (l r : Bits) :
    step (rt 5 l (z r)) = rt 32 (z l) r := by
  have h : code 5 false = 130 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a5_1 (l r : Bits) :
    step (rt 5 l (i r)) = lt 5 l (i r) := by
  have h : code 5 true = 21 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a6_0 (l r : Bits) :
    step (rt 6 l (z r)) = rt 3 (z l) r := by
  have h : code 6 false = 14 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a6_1 (l r : Bits) :
    step (rt 6 l (i r)) = rt 6 (i l) r := by
  have h : code 6 true = 27 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a25_0 (l r : Bits) :
    step (rt 25 l (z r)) = rt 28 (z l) r := by
  have h : code 25 false = 114 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a25_1 (l r : Bits) :
    step (rt 25 l (i r)) = rt 25 (i l) r := by
  have h : code 25 true = 103 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a26_0 (l r : Bits) :
    step (rt 26 l (z r)) = rt 27 (i l) r := by
  have h : code 26 false = 111 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a26_1 (l r : Bits) :
    step (rt 26 l (i r)) = rt 26 (i l) r := by
  have h : code 26 true = 107 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a27_0 (l r : Bits) :
    step (rt 27 l (z r)) = rt 27 (i l) r := by
  have h : code 27 false = 111 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a27_1 (l r : Bits) :
    step (rt 27 l (i r)) = lt 25 l (z r) := by
  have h : code 27 true = 100 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a28_0 (l r : Bits) :
    step (rt 28 l (z r)) = lt 29 l (z r) := by
  have h : code 28 false = 116 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a28_1 (l r : Bits) :
    step (rt 28 l (i r)) = rt 25 (i l) r := by
  have h : code 28 true = 103 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a29_0 (l r : Bits) :
    step (rt 29 l (z r)) = rt 30 (z l) r := by
  have h : code 29 false = 122 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a29_1 (l r : Bits) :
    step (rt 29 l (i r)) = lt 31 l (i r) := by
  have h : code 29 true = 125 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a30_0 (l r : Bits) :
    step (rt 30 l (z r)) = rt 29 (z l) r := by
  have h : code 30 false = 118 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a30_1 (l r : Bits) :
    step (rt 30 l (i r)) = rt 29 (i l) r := by
  have h : code 30 true = 119 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a31_0 (l r : Bits) :
    step (rt 31 l (z r)) = lt 45 l (z r) := by
  have h : code 31 false = 180 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a31_1 (l r : Bits) :
    step (rt 31 l (i r)) = lt 28 l (i r) := by
  have h : code 31 true = 113 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a32_0 (l r : Bits) :
    step (rt 32 l (z r)) = rt 31 (i l) r := by
  have h : code 32 false = 127 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a32_1 (l r : Bits) :
    step (rt 32 l (i r)) = lt 2 l (i r) := by
  have h : code 32 true = 9 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a45_0 (l r : Bits) :
    step (rt 45 l (z r)) = rt 25 (z l) r := by
  have h : code 45 false = 102 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a45_1 (l r : Bits) :
    step (rt 45 l (i r)) = lt 65 l (i r) := by
  have h : code 45 true = 261 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a47_0 (l r : Bits) :
    step (rt 47 l (z r)) = lt 2 l (i r) := by
  have h : code 47 false = 9 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

theorem a47_1 (l r : Bits) :
    step (rt 47 l (i r)) = lt 47 l (i r) := by
  have h : code 47 true = 189 := by decide +kernel
  rw [atCell _ _ _ _ (by decide),h]
  rfl

set_option linter.unusedSimpArgs false
theorem fill (l r : Bits) : Go (rt 47 l (z r)) (lt 2 l (i r)) := by
  apply go 1
  simp only [run, lt_i, lt_z, a2_0, a2_1, a3_0, a3_1, a4_0, a4_1, a5_0, a5_1, a6_0, a6_1, a25_0, a25_1, a26_0, a26_1, a27_0, a27_1, a28_0, a28_1, a29_0, a29_1, a30_0, a30_1, a31_0, a31_1, a32_0, a32_1, a45_0, a45_1, a47_0, a47_1]

theorem borrow (l r : Bits) : Go (rt 2 l (i (i r))) (lt 47 l (z (i r))) := by
  apply go 1
  simp only [run, lt_i, lt_z, a2_0, a2_1, a3_0, a3_1, a4_0, a4_1, a5_0, a5_1, a6_0, a6_1, a25_0, a25_1, a26_0, a26_1, a27_0, a27_1, a28_0, a28_1, a29_0, a29_1, a30_0, a30_1, a31_0, a31_1, a32_0, a32_1, a45_0, a45_1, a47_0, a47_1]

theorem zero_exit (l r : Bits) : Go (rt 6 l (z (z r))) (rt 26 (z (z l)) r) := by
  apply go 2
  simp only [run, lt_i, lt_z, a2_0, a2_1, a3_0, a3_1, a4_0, a4_1, a5_0, a5_1, a6_0, a6_1, a25_0, a25_1, a26_0, a26_1, a27_0, a27_1, a28_0, a28_1, a29_0, a29_1, a30_0, a30_1, a31_0, a31_1, a32_0, a32_1, a45_0, a45_1, a47_0, a47_1]

theorem zero_sep (l r : Bits) : Go (rt 6 l (z (i r))) (rt 6 (z l) (i r)) := by
  apply go 3
  simp only [run, lt_i, lt_z, a2_0, a2_1, a3_0, a3_1, a4_0, a4_1, a5_0, a5_1, a6_0, a6_1, a25_0, a25_1, a26_0, a26_1, a27_0, a27_1, a28_0, a28_1, a29_0, a29_1, a30_0, a30_1, a31_0, a31_1, a32_0, a32_1, a45_0, a45_1, a47_0, a47_1]

theorem zero_hit (l r : Bits) : Go (rt 3 (z l) (i r)) (rt 6 (i (z l)) r) := by
  apply go 3
  simp only [run, lt_i, lt_z, a2_0, a2_1, a3_0, a3_1, a4_0, a4_1, a5_0, a5_1, a6_0, a6_1, a25_0, a25_1, a26_0, a26_1, a27_0, a27_1, a28_0, a28_1, a29_0, a29_1, a30_0, a30_1, a31_0, a31_1, a32_0, a32_1, a45_0, a45_1, a47_0, a47_1]

theorem positive (l r : Bits) : Go (rt 3 (i l) (i r)) (rt 5 (z (i l)) r) := by
  apply go 7
  simp only [run, lt_i, lt_z, a2_0, a2_1, a3_0, a3_1, a4_0, a4_1, a5_0, a5_1, a6_0, a6_1, a25_0, a25_1, a26_0, a26_1, a27_0, a27_1, a28_0, a28_1, a29_0, a29_1, a30_0, a30_1, a31_0, a31_1, a32_0, a32_1, a45_0, a45_1, a47_0, a47_1]

theorem bottom (l r : Bits) : Go (rt 2 (z l) (z (i r))) (rt 5 (z (i (z l))) r) := by
  apply go 2
  simp only [run, lt_i, lt_z, a2_0, a2_1, a3_0, a3_1, a4_0, a4_1, a5_0, a5_1, a6_0, a6_1, a25_0, a25_1, a26_0, a26_1, a27_0, a27_1, a28_0, a28_1, a29_0, a29_1, a30_0, a30_1, a31_0, a31_1, a32_0, a32_1, a45_0, a45_1, a47_0, a47_1]

theorem shift (l r : Bits) : Go (rt 5 (z l) (i r)) (rt 5 (z (i l)) r) := by
  apply go 5
  simp only [run, lt_i, lt_z, a2_0, a2_1, a3_0, a3_1, a4_0, a4_1, a5_0, a5_1, a6_0, a6_1, a25_0, a25_1, a26_0, a26_1, a27_0, a27_1, a28_0, a28_1, a29_0, a29_1, a30_0, a30_1, a31_0, a31_1, a32_0, a32_1, a45_0, a45_1, a47_0, a47_1]

theorem shift_sep (l r : Bits) : Go (rt 5 (z l) (z (i r))) (rt 5 (z (i (z l))) r) := by
  apply go 4
  simp only [run, lt_i, lt_z, a2_0, a2_1, a3_0, a3_1, a4_0, a4_1, a5_0, a5_1, a6_0, a6_1, a25_0, a25_1, a26_0, a26_1, a27_0, a27_1, a28_0, a28_1, a29_0, a29_1, a30_0, a30_1, a31_0, a31_1, a32_0, a32_1, a45_0, a45_1, a47_0, a47_1]

theorem shifted_exit (l r : Bits) : Go (rt 5 (z l) (z (z (i r)))) (rt 25 (i (z (z l))) (i r)) := by
  apply go 4
  simp only [run, lt_i, lt_z, a2_0, a2_1, a3_0, a3_1, a4_0, a4_1, a5_0, a5_1, a6_0, a6_1, a25_0, a25_1, a26_0, a26_1, a27_0, a27_1, a28_0, a28_1, a29_0, a29_1, a30_0, a30_1, a31_0, a31_1, a32_0, a32_1, a45_0, a45_1, a47_0, a47_1]

#print axioms shifted_exit
end Unary
