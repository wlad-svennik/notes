import Progress

namespace Wall
open Unary

abbrev Slot := Fin 8
abbrev Regs := Slot → Nat

def fileList (v : Regs) : List Nat := List.ofFn v

def upd (v : Regs) (i : Slot) (b : Bool) : Regs :=
  fun j => if j = i then after b (v i) else v j

private theorem file_set (v : Regs) (j : Slot) (b : Bool) :
    fileList (upd v j b) = (fileList v).set j.val (after b (v j)) := by
  apply List.ext_getElem
  · simp [fileList]
  · intro k hk hk'
    simp only [fileList, List.getElem_set, List.getElem_ofFn, upd, Fin.ext_iff]
    by_cases he : k = j.val
    · rw [ite_eq_left he, ite_eq_left he.symm]
    · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]

theorem file_progress (b : Bool) (j : Slot) (v : Regs) (pad : Nat) (r : Bits) :
    Prog (lt (selector b j.val) (stored (fileList v) pad) (i r))
      (rt (ret (works b (v j)))
        (stored (fileList (upd v j b)) (pad + (works b (v j)).toNat)) (i r)) := by
  let ps := (fileList v).take j.val
  let vs := (fileList v).drop (j.val + 1)
  have hj : j.val < (fileList v).length := by simp [fileList]
  have hp : ps.length = j.val := by
    exact (List.length_take).trans (Nat.min_eq_left (Nat.le_of_lt hj))
  have old : fileList v = ps ++ v j :: vs := by
    have keep : fileList v = (fileList v).set j.val (v j) := by
      apply List.ext_getElem
      · simp
      · intro k hk hk'
        rw [List.getElem_set]
        by_cases h : j.val = k
        · subst k
          simp only [fileList, List.getElem_ofFn, ↓reduceIte]
        · simp [h]
    exact keep.trans (by rw [List.set_eq_take_append_cons_drop, ite_eq_left hj])
  have new : fileList (upd v j b) = ps ++ after b (v j) :: vs := by
    rw [file_set, List.set_eq_take_append_cons_drop, ite_eq_left hj]
  have p := engine_progress b ps (by rw [hp]; exact j.isLt) (v j) vs pad r
  rw [hp, ← old, ← new] at p
  exact p

def Holds (z : Nat) (v : Regs) : Prop :=
  ∀ j : Slot, z.testBit j.val = true → v j = 0

def okMask (z : Nat) (b : Bool) (j : Slot) (ok : Bool) : Nat :=
  if b then z &&& (z ^^^ 2 ^ j.val)
  else if ok then z else z ||| 2 ^ j.val

theorem weakMask {z z' : Nat} {v : Regs} (h : Holds z v) (e : z' &&& z = z') :
    Holds z' v := by
  intro j hj
  apply h j
  have q := congrArg (fun n : Nat => n.testBit j.val) e
  simpa [Nat.testBit_and, hj] using q

theorem failed {z : Nat} {v : Regs} (h : Holds z v) (j : Slot)
    (e : z.testBit j.val = true) : works false (v j) = false ∧ upd v j false = v := by
  have hj := h j e
  constructor
  · simp [works, hj]
  · funext k
    by_cases he : k = j <;> simp [upd, he, after, hj]

theorem newMask {z : Nat} {v : Regs} (h : Holds z v) (b : Bool) (j : Slot) :
    Holds (okMask z b j (works b (v j))) (upd v j b) := by
  intro k hk
  by_cases e : k = j
  · subst k
    cases b with
    | true =>
      cases t : z.testBit j.val <;>
        simp [okMask, Nat.testBit_and, Nat.testBit_xor, t] at hk
    | false =>
      by_cases hj : v j = 0
      · simp [upd, after, hj]
      · simp [okMask, works, hj] at hk
        exact (hj (h j hk)).elim
  · have ne : j.val ≠ k.val := fun he => e (Fin.ext he.symm)
    simp [upd, e]
    apply h k
    cases t : works b (v j) <;> cases b <;>
      simpa [okMask, t, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
        Nat.testBit_two_pow, ne] using hk

#print axioms file_progress
#print axioms newMask
#print axioms weakMask
#print axioms failed
end Wall
