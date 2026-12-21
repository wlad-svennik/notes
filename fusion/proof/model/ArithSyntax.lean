import Std

/- Two separate de Bruijn contexts. The flag is false for PA and true
   for two-sorted Z₂. Only the latter has membership and set quantifiers.
   Set equality abbreviates agreement on all numbers. -/
namespace Arith
inductive Term
  | var (i : Nat)
  | zero
  | succ (x : Term)
  | add (x y : Term)
  | mul (x y : Term)

inductive Formula (b : Bool)
  | bot
  | eq (x y : Term)
  | mem (h : b=true) (x : Term) (i : Nat)
  | imp (a c : Formula b)
  | all (a : Formula b)
  | sets (h : b=true) (a : Formula b)

variable {b : Bool}
open Term Formula

def push {α : Type} (x : α) (ρ : Nat → α) : Nat → α
  | 0 => x
  | n+1 => ρ n

def Term.sub (s : Nat → Term) : Term → Term
  | var i => s i
  | zero => zero
  | succ x => succ (x.sub s)
  | add x y => add (x.sub s) (y.sub s)
  | mul x y => mul (x.sub s) (y.sub s)

def up (s : Nat → Term) := push (var 0) (fun i => (s i).sub (fun j => var (j+1)))
def upS (s : Nat → Nat) := push 0 (fun i => s i + 1)
def Formula.sub (s : Nat → Term) (t : Nat → Nat) : Formula b → Formula b
  | bot => bot
  | eq x y => eq (x.sub s) (y.sub s)
  | mem h x i => mem h (x.sub s) (t i)
  | imp a c => imp (a.sub s t) (c.sub s t)
  | all a => all (a.sub (up s) t)
  | sets h a => sets h (a.sub s (upS t))

def inst (a : Formula b) (x : Term) := a.sub (push x var) id
def neg (a : Formula b) := imp a bot
def both (a c : Formula b) := neg (imp a (neg c))
def iffF (a c : Formula b) := both (imp a c) (imp c a)
def inductionAx (a : Formula b) :=
  imp (inst a zero)
    (imp (all (imp a (a.sub (push (succ (var 0)) (fun i => var (i+1))) id))) (all a))
def comprehensionAx (h : b=true) (a : Formula b) :=
  neg (sets h (neg (all (iffF (mem h (var 0) 0) (a.sub var Nat.succ)))))

inductive Axiom : Formula b → Prop
  | nonzero (x) : Axiom (neg (eq (succ x) zero))
  | injective (x y) : Axiom (imp (eq (succ x) (succ y)) (eq x y))
  | add0 (x) : Axiom (eq (add x zero) x)
  | addS (x y) : Axiom (eq (add x (succ y)) (succ (add x y)))
  | mul0 (x) : Axiom (eq (mul x zero) zero)
  | mulS (x y) : Axiom (eq (mul x (succ y)) (add (mul x y) x))
  | ind (a) : Axiom (inductionAx a)
  | comp (h : b=true) (a) : Axiom (comprehensionAx h a)

inductive Proof : Formula b → Prop
  | ax {a} : Axiom a → Proof a
  | k (a c) : Proof (imp a (imp c a))
  | s (a c d) : Proof (imp (imp a (imp c d)) (imp (imp a c) (imp a d)))
  | classical (a) : Proof (imp (neg (neg a)) a)
  | absurd (a) : Proof (imp bot a)
  | mp {a c} : Proof (imp a c) → Proof a → Proof c
  | sub {a} (s t) : Proof a → Proof (a.sub s t)
  | refl (x) : Proof (eq x x)
  | subst (a x y) : Proof (imp (eq x y) (imp (inst a x) (inst a y)))
  | gen {a} : Proof a → Proof (all a)
  | spec (a x) : Proof (imp (all a) (inst a x))
  | dist (a c) : Proof (imp (all (imp a c)) (imp (all a) (all c)))
  | vac (a) : Proof (imp a (all (a.sub (fun i => var (i+1)) id)))
  | genS (h : b=true) {a} : Proof a → Proof (sets h a)
  | specS (h : b=true) (a i) : Proof (imp (sets h a) (a.sub var (push i id)))
  | distS (h : b=true) (a c) : Proof (imp (sets h (imp a c)) (imp (sets h a) (sets h c)))
  | vacS (h : b=true) (a) : Proof (imp a (sets h (a.sub var Nat.succ)))

def Inconsistent (b : Bool) := Proof (b:=b) bot

structure Structure where
  Num : Type
  SetSort : Type
  z : Num
  s : Num → Num
  plus : Num → Num → Num
  times : Num → Num → Num
  elem : Num → SetSort → Prop

namespace Structure
variable (M : Structure)
def eval (ρ : Nat → M.Num) : Term → M.Num
  | var i => ρ i
  | zero => M.z
  | succ x => M.s (eval ρ x)
  | add x y => M.plus (eval ρ x) (eval ρ y)
  | mul x y => M.times (eval ρ x) (eval ρ y)
def holds (ρ : Nat → M.Num) (σ : Nat → M.SetSort) : Formula b → Prop
  | bot => False
  | eq x y => M.eval ρ x = M.eval ρ y
  | mem _ x i => M.elem (M.eval ρ x) (σ i)
  | imp a c => holds ρ σ a → holds ρ σ c
  | all a => ∀ x, holds (push x ρ) σ a
  | sets _ a => ∀ X, holds ρ (push X σ) a

structure Laws (b : Bool) : Prop where
  inhabited : Nonempty M.SetSort
  nz : ∀ x, M.s x ≠ M.z
  inj : ∀ x y, M.s x = M.s y → x=y
  add0 : ∀ x, M.plus x M.z = x
  addS : ∀ x y, M.plus x (M.s y) = M.s (M.plus x y)
  mul0 : ∀ x, M.times x M.z = M.z
  mulS : ∀ x y, M.times x (M.s y) = M.plus (M.times x y) x
  ind : ∀ (a : Formula b) ρ σ, M.holds (push M.z ρ) σ a →
    (∀ x, M.holds (push x ρ) σ a → M.holds (push (M.s x) ρ) σ a) →
    ∀ x, M.holds (push x ρ) σ a
  ext : ∀ X Y, (∀ x, M.elem x X ↔ M.elem x Y) → X = Y
  comp : b=true → ∀ (a : Formula b) ρ σ, ∃ X, ∀ x, M.elem x X ↔ M.holds (push x ρ) σ a

theorem evalSub (a : Term) (s : Nat → Term) (ρ) :
    M.eval ρ (a.sub s) = M.eval (fun i => M.eval ρ (s i)) a := by
  induction a <;> simp_all only [Term.sub,eval]

theorem holdsSub (a : Formula b) (s t ρ σ) :
    M.holds ρ σ (a.sub s t) =
      M.holds (fun i => M.eval ρ (s i)) (fun i => σ (t i)) a := by
  induction a generalizing s t ρ σ with
  | bot => rfl
  | eq => simp only [Formula.sub,holds,evalSub]
  | mem => simp only [Formula.sub,holds,evalSub]
  | imp _ _ ha hc => simp only [Formula.sub,holds,ha,hc]
  | all a ih =>
    simp only [Formula.sub,holds,ih]
    apply congrArg (fun f : M.Num → Prop => ∀ x, f x)
    funext x
    have h : (fun i => M.eval (push x ρ) (up s i)) = push x (fun i => M.eval ρ (s i)) := by
      funext i;cases i
      · rfl
      · simp only [up,push,evalSub,eval]
    rw [h]
  | sets h a ih =>
    simp only [Formula.sub,holds,ih]
    apply congrArg (fun f : M.SetSort → Prop => ∀ x, f x)
    funext x
    have e : (fun i => push x σ (upS t i)) = push x (fun i => σ (t i)) := by
      funext i;cases i <;> rfl
    rw [e]

theorem holdsInst (a : Formula b) (x ρ σ) :
    M.holds ρ σ (inst a x) = M.holds (push (M.eval ρ x) ρ) σ a := by
  rw [inst,holdsSub]
  have e : (fun i => M.eval ρ (push x var i)) = push (M.eval ρ x) ρ := by
    funext i;cases i <;> rfl
  rw [e];rfl

theorem valid (L : M.Laws b) {a} (h : Axiom (b:=b) a) (ρ σ) : M.holds ρ σ a := by
  cases h with
  | nonzero => exact L.nz _
  | injective => exact L.inj _ _
  | add0 => exact L.add0 _
  | addS => exact L.addS _ _
  | mul0 => exact L.mul0 _
  | mulS => exact L.mulS _ _
  | ind a =>
    simp only [inductionAx,holds,holdsInst,holdsSub,eval]
    intro z step
    apply L.ind a ρ σ z
    intro x i
    have e : (fun j => M.eval (push x ρ) (push (succ (var 0)) (fun n => var (n+1)) j)) =
        push (M.s x) ρ := by funext j;cases j <;> rfl
    have f := step x i
    rw [e] at f
    exact f
  | comp h a =>
    obtain ⟨X,e⟩ := L.comp h a ρ σ
    simp only [comprehensionAx,neg,iffF,both,holds,holdsSub,eval,push]
    exact fun n => n X (fun x bad => bad (e x).mp (e x).mpr)

theorem sound (L : M.Laws b) {a : Formula b} (h : Proof a) :
    ∀ ρ σ, M.holds ρ σ a := by
  induction h with
  | ax h => exact M.valid L h
  | k => exact fun _ _ x _ => x
  | s => exact fun _ _ f g x => f x (g x)
  | classical => exact fun _ _ => Classical.byContradiction
  | absurd => exact fun _ _ => False.elim
  | mp _ _ f x => exact fun ρ σ => f ρ σ (x ρ σ)
  | sub _ _ _ ih => intro ρ σ;rw [holdsSub];exact ih _ _
  | refl => exact fun _ _ => rfl
  | subst =>
    intro ρ σ
    simp only [holds,holdsInst]
    intro e
    rw [e];exact id
  | gen _ ih => exact fun ρ σ x => ih (push x ρ) σ
  | spec => intro ρ σ;simp only [holds,holdsInst];exact fun f => f _
  | dist => exact fun _ _ f g x => f x (g x)
  | vac => intro ρ σ;simp only [holds,holdsSub,eval,push];exact fun h _ => h
  | genS _ _ ih => exact fun ρ σ x => ih ρ (push x σ)
  | specS h a i =>
    intro ρ σ
    simp only [holds,holdsSub,eval]
    have e : (fun j => σ (push i id j)) = push (σ i) σ := by funext j;cases j <;> rfl
    rw [e];exact fun f => f _
  | distS => exact fun _ _ f g x => f x (g x)
  | vacS => intro ρ σ;simp only [holds,holdsSub,eval,push];exact fun h _ => h

theorem no_refutation (L : M.Laws b) : ¬ Inconsistent b := by
  obtain ⟨X⟩ := L.inhabited
  exact fun h => M.sound L h (fun _ => M.z) (fun _ => X)
end Structure
end Arith
#print axioms Arith.Structure.no_refutation
