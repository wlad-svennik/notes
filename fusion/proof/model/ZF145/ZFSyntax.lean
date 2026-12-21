import Std

/-!
Classical first-order logic with equality and a single binary relation.
Variables are de Bruijn indices. Variables other than the bound ones are
parameters. A proof is a finite tree, without an oracle for validity.
-/
namespace ZF150

inductive Formula
  | bot
  | eq (x y : Nat)
  | mem (x y : Nat)
  | imp (a b : Formula)
  | all (body : Formula)
  deriving DecidableEq

namespace Formula
def neg (a : Formula) := imp a bot
def both (a b : Formula) := neg (imp a (neg b))
def either (a b : Formula) := imp (neg a) b
def iffF (a b : Formula) := both (imp a b) (imp b a)
def ex (a : Formula) := neg (all (neg a))
def up (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => σ n + 1
def rename (σ : Nat → Nat) : Formula → Formula
  | bot => bot
  | eq i j => eq (σ i) (σ j)
  | mem i j => mem (σ i) (σ j)
  | imp a b => imp (rename σ a) (rename σ b)
  | all a => all (rename (up σ) a)
def sub (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => n
def inst (a : Formula) (x : Nat) := a.rename (sub x)

/-- Use a binary formula with arguments i and j under three new binders. -/
def use2 (p : Formula) (i j : Nat) : Formula :=
  p.rename (fun | 0 => i | 1 => j | n+2 => n+3)
def emptyAt (i : Nat) := all (neg (mem 0 (i+1)))
def successor (x y : Nat) :=
  all (iffF (mem 0 (y+1)) (either (mem 0 (x+1)) (eq 0 (x+1))))
def functional (p : Formula) :=
  all (imp (mem 0 1) (all (all
    (imp (both (use2 p 1 2) (use2 p 0 2)) (eq 1 0)))))
def rangeSet (p : Formula) :=
  ex (all (iffF (mem 0 1) (ex (both (mem 0 3) (use2 p 1 0)))))
end Formula

open Formula

/-- The usual ZF axioms. Replacement allows partial functional relations on
the source set. Separation and Replacement range over finitary formulas.
Renaming permits arbitrary free parameters, including the source set. -/
inductive Axiom : Formula → Prop
  | ext : Axiom (imp (all (iffF (mem 0 1) (mem 0 2))) (eq 0 1))
  | empty : Axiom (ex (emptyAt 0))
  | pair : Axiom (ex (all (iffF (mem 0 1) (either (eq 0 2) (eq 0 3)))))
  | union : Axiom (ex (all (iffF (mem 0 1) (ex (both (mem 0 3) (mem 1 0))))))
  | power : Axiom (ex (all (iffF (mem 0 1) (all (imp (mem 0 1) (mem 0 3))))))
  | infinity : Axiom (ex (both (ex (both (mem 0 1) (emptyAt 0)))
      (all (imp (mem 0 1) (ex (both (mem 0 2) (successor 1 0)))))))
  | foundation : Axiom (imp (ex (mem 0 1))
      (ex (both (mem 0 1) (all (imp (mem 0 1) (neg (mem 0 2)))))))
  | separation (p : Formula) : Axiom (ex (all
      (iffF (mem 0 1) (both (mem 0 2) (p.rename (up Nat.succ))))))
  | replacement (p : Formula) : Axiom (imp (functional p) (rangeSet p))

/-- A Hilbert system with generalization, renaming and equality substitution.
The shift in vacuity ensures there is no free occurrence of the bound name. -/
inductive Proof : Formula → Prop
  | ax {p} : Axiom p → Proof p
  | k (p q) : Proof (imp p (imp q p))
  | s (p q r) : Proof (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))
  | classical (p) : Proof (imp (neg (neg p)) p)
  | absurd (p) : Proof (imp bot p)
  | mp {p q} : Proof (imp p q) → Proof p → Proof q
  | generalize {p} : Proof p → Proof (all p)
  | ren {p} (x y : Nat) : Proof p → Proof (p.rename (fun i => if i=x then y else i))
  | spec (p x) : Proof (imp (all p) (p.inst x))
  | dist (p q) : Proof (imp (all (imp p q)) (imp (all p) (all q)))
  | vac (p) : Proof (imp p (all (p.rename Nat.succ)))
  | refl (x) : Proof (eq x x)
  | subst (p : Formula) (x y : Nat) : Proof (imp (eq x y) (imp (p.inst x) (p.inst y)))

def Inconsistent := Proof bot

universe u
variable {V : Type u}
def push (x : V) (ρ : Nat → V) : Nat → V
  | 0 => x
  | n+1 => ρ n

def holds (r : V → V → Prop) (ρ : Nat → V) : Formula → Prop
  | bot => False
  | eq i j => ρ i = ρ j
  | mem i j => r (ρ i) (ρ j)
  | imp a b => holds r ρ a → holds r ρ b
  | all a => ∀ x, holds r (push x ρ) a

variable (r : V → V → Prop)
theorem rename_holds (a : Formula) (σ : Nat → Nat) (ρ : Nat → V) :
    holds r ρ (a.rename σ) ↔ holds r (fun i => ρ (σ i)) a := by
  induction a generalizing σ ρ with
  | bot | eq | mem => rfl
  | imp p q hp hq => simp only [rename,holds,hp,hq]
  | all p ih =>
    simp only [rename,holds,ih]
    apply forall_congr'
    intro x
    have t : (fun i => push x ρ (up σ i)) = push x (fun i => ρ (σ i)) := by
      funext i; cases i <;> rfl
    rw [t]

theorem inst_holds (a : Formula) (x : Nat) (ρ : Nat → V) :
    holds r ρ (a.inst x) ↔ holds r (push (ρ x) ρ) a := by
  rw [inst,rename_holds]
  have e : (fun i => ρ (sub x i)) = push (ρ x) ρ := by funext i; cases i <;> rfl
  rw [e]

theorem sound (ok : ∀ p, Axiom p → ∀ ρ, holds r ρ p)
    {a} (h : Proof a) : ∀ ρ, holds r ρ a := by
  induction h with
  | ax h => exact ok _ h
  | k => exact fun _ x _ => x
  | s => exact fun _ f g x => f x (g x)
  | classical => exact fun _ => Classical.byContradiction
  | absurd => exact fun _ => False.elim
  | mp _ _ f g => exact fun ρ => f ρ (g ρ)
  | generalize _ h => exact fun ρ x => h (push x ρ)
  | ren x y _ h => exact fun ρ => (rename_holds r _ _ ρ).mpr (h _)
  | spec p x => exact fun ρ e => (inst_holds r p x ρ).mpr (e (ρ x))
  | dist => exact fun _ f g x => f x (g x)
  | vac p =>
    intro ρ h x
    exact (rename_holds r p Nat.succ (push x ρ)).mpr h
  | refl => exact fun _ => rfl
  | subst p x y =>
    intro ρ e h
    change ρ x = ρ y at e
    apply (inst_holds r p y ρ).mpr
    rw [← e]; exact (inst_holds r p x ρ).mp h

#print axioms sound
end ZF150
