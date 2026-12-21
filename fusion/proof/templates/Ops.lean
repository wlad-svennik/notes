import Micro
import Image
namespace Micro
open Loc

def loc (j : Wall.Slot) : Loc :=
  match j.val with
  | 0 => O
  | 1 => T
  | 2 => R
  | 3 => B
  | 4 => C
  | 5 => L
  | 6 => S
  | _ => W

def ops (p : Nat) : Op :=
 if p < @@PC0@@ then
   let d := Wall.read p
   if d.b then .up (loc d.j) d.yes else .dn (loc d.j) d.yes d.no
 else .halt

def toRegs (m : Mem) : Wall.Regs := fun j => get m (loc j)

theorem put_upd (m : Mem) (j : Wall.Slot) (b : Bool) :
    toRegs (put m (loc j) (Unary.after b (get m (loc j)))) = Wall.upd (toRegs m) j b := by
  funext k
  have inj : ∀ u v : Wall.Slot, loc u = loc v → u = v := by decide +kernel
  by_cases h : j=k
  · subst k;simp [toRegs,Wall.upd]
  · have z : loc j ≠ loc k := fun e => h (inj _ _ e)
    simp [toRegs,Wall.upd,Ne.symm h,z]

theorem nonhalt {p : Nat} (h : ops p ≠ .halt) : p < @@PC0@@ := by
  apply Classical.byContradiction
  intro n
  exact h (by simp [ops,n])

-- A missing W must never be selected before the borrow. All instructions
-- using this slot are replaced by an operation with no Steps constructors.
def ops7 (p : Nat) : Op :=
  if (Wall.read p).j.val < 7 then ops p else .halt

theorem selected {p : Nat} (h : ops7 p ≠ .halt) :
    ops p = ops7 p ∧ (Wall.read p).j.val < 7 := by
  unfold ops7 at *
  split at h <;> rename_i e
  · exact ⟨(ite_eq_left e).symm,e⟩
  · exact (h rfl).elim

theorem Steps.thaw {p q : Nat} {m n : Mem} (e : Steps ops7 p m q n) :
    Steps ops p m q n := by
  induction e with
  | tick h => exact .tick ((selected (by rw [h]; exact Op.noConfusion)).1.trans h)
  | yes h v => exact .yes ((selected (by rw [h]; exact Op.noConfusion)).1.trans h) v
  | no h v => exact .no ((selected (by rw [h]; exact Op.noConfusion)).1.trans h) v
  | trans _ _ x y => exact x.trans y

#print axioms Steps.thaw
end Micro
