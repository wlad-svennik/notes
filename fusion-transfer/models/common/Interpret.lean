import ArithSyntax
import Arithmetic

/- The set sort consists of actual extensions on the number domain.
   Quantifiers over that sort are interpreted by quantifiers over codes.
   No external powerset or standardness assumption enters the proof. -/
namespace Internal.Numbers
open World Arith
noncomputable section
variable {P : Type} [World P] [Iteration P] {b : Bool}
set_option maxHeartbeats 2000000

structure Coding (P : Type) [World P] [Iteration P] (b : Bool) where
  Y : P → P → Prop
  test : Test (fun z => Y (l z) (r z))
  codes : b=true → ∀ {A : P → Prop}, Test A → ∃ e, ∀ x, N x → (Y e x ↔ A x)

def firstOrder (P : Type) [World P] [Iteration P] : Coding P false :=
  ⟨fun _ _ => False,const (bit (P:=P) False),by intro h;cases h⟩

def secondOrder (P : Type) [World P] [Iteration P] [Subsets P] : Coding P true :=
  ⟨Subsets.Y,Subsets.test,fun _ _ m => Subsets.code ms p m⟩

abbrev Num (P : Type) [World P] [Iteration P] := {x : P // N x}
namespace Coding
variable (c : Coding P b)
def extn (e : P) (x : Num P) := c.Y e x.val
def Sets := {X : Num P → Prop // ∃ e, c.extn e = X}
def fromCode (e : P) : c.Sets := ⟨_,e,rfl⟩
def code (X : c.Sets) : P := X.property.choose
theorem onto (X : c.Sets) : c.fromCode (c.code X) = X := Subtype.ext X.property.choose_spec
end Coding

namespace Ops
variable (o : Ops P)
def model (c : Coding P b) : Structure where
  Num := Num P
  SetSort := c.Sets
  z := ⟨p,zero⟩
  s x := ⟨S x.val,succ x.property⟩
  plus x y := ⟨o.add x.val y.val,((o.plus _ x.property).2 _ y.property).1⟩
  times x y := ⟨o.mul x.val y.val,((o.times _ x.property).2 _ y.property).1⟩
  elem x X := X.val x

def value (ρ : Nat → P) : Term → P
  | .var i => ρ i
  | .zero => p
  | .succ t => S (value ρ t)
  | .add t u => o.add (value ρ t) (value ρ u)
  | .mul t u => o.mul (value ρ t) (value ρ u)

theorem mv (a : Term) (ρ : P → Nat → P) (m : ∀ i, Map (fun x => ρ x i)) :
    Map (fun x => o.value (ρ x) a) := by
  induction a with
  | var i => exact m i
  | zero => exact const p
  | succ _ h => exact comp ms h
  | add _ _ h i => exact binaryMap (g:=o.add) o.ma h i
  | mul _ _ h i => exact binaryMap (g:=o.mul) o.mm h i

variable (c : Coding P b)
theorem evalVal (a : Term) (ρ : Nat → Num P) :
    o.value (fun i => (ρ i).val) a = ((o.model c).eval ρ a : Num P).val := by
  induction a <;> simp only [value,Structure.eval] <;>
    (first | rfl | (simp_all only [model];done))

def tr (ρ σ : Nat → P) : Formula b → Prop
  | .bot => False
  | .eq t u => o.value ρ t = o.value ρ u
  | .mem _ t i => c.Y (σ i) (o.value ρ t)
  | .imp a d => tr ρ σ a → tr ρ σ d
  | .all a => ∀ y, N y → tr (push y ρ) σ a
  | .sets _ a => ∀ e, tr ρ (push e σ) a

theorem tested (a : Formula b) (ρ σ : P → Nat → P)
    (m : ∀ i, Map (fun x => ρ x i)) (n : ∀ i, Map (fun x => σ x i)) :
    Test (fun x => o.tr c (ρ x) (σ x) a) := by
  induction a generalizing ρ σ with
  | bot => exact const (bit (P:=P) False)
  | eq t u => exact teq (o.mv t ρ m) (o.mv u ρ m)
  | mem _ t i => exact binaryTest (g:=c.Y) c.test (n i) (o.mv t ρ m)
  | imp _ _ h i => exact timp (h ρ σ m n) (i ρ σ m n)
  | all a h =>
    apply tall (A:=fun x y => N y → o.tr c (push y (ρ x)) (σ x) a)
    apply timp (via tn projR)
    exact h _ _ (by rintro (_|i);exact projR;exact comp (m i) projL)
      (fun i => comp (n i) projL)
  | sets _ a h =>
    apply tall (A:=fun x e => o.tr c (ρ x) (push e (σ x)) a)
    exact h _ _ (fun i => comp (m i) projL)
      (by rintro (_|i);exact projR;exact comp (n i) projL)

theorem translate (a : Formula b) (ρ : Nat → Num P) (σ : Nat → c.Sets)
    (τ : Nat → P) (ok : ∀ i, c.fromCode (τ i) = σ i) :
    o.tr c (fun i => (ρ i).val) τ a ↔ (o.model c).holds ρ σ a := by
  induction a generalizing ρ σ τ with
  | bot => exact Iff.rfl
  | eq t u =>
    simp only [tr,Structure.holds]
    rw [o.evalVal c t,o.evalVal c u]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  | mem _ t i =>
    simp only [tr,Structure.holds]
    rw [o.evalVal c t,← ok i]
    exact Iff.rfl
  | imp _ _ h i =>
    simp only [tr,Structure.holds]
    rw [h ρ σ τ ok,i ρ σ τ ok]
  | all a h =>
    simp only [tr,Structure.holds]
    have spec (x : Num P) := h (push x ρ) σ τ ok
    have e (x : Num P) : (fun i => (push x ρ i).val) =
        push x.val (fun i => (ρ i).val) := by funext i;cases i <;> rfl
    simp only [e] at spec
    exact ⟨fun f x => (spec x).mp (f _ x.property),
      fun f x i => (spec ⟨x,i⟩).mpr (f _)⟩
  | sets _ a h =>
    simp only [tr,Structure.holds]
    have spec (e : P) := h ρ (push (c.fromCode e) σ) (push e τ)
      (by rintro (_|i);rfl;exact ok i)
    constructor
    · intro f X
      have t := (spec (c.code X)).mp (f _)
      rw [c.onto X] at t
      exact t
    · exact fun f e => (spec e).mpr (f _)

/-- Every instance with parameters is tested on the subdomain N. -/
theorem predicate (a : Formula b) (ρ : Nat → Num P) (σ : Nat → c.Sets) :
    ∃ A : P → Prop, Test A ∧ ∀ x : Num P, A x.val ↔ (o.model c).holds (push x ρ) σ a := by
  let τ (i : Nat) := c.code (σ i)
  refine ⟨_,o.tested c a (fun x => push x (fun i => (ρ i).val)) (fun _ => τ)
    (by rintro (_|i);exact input;exact const _) (fun _ => const _),?_⟩
  intro x
  have h := o.translate c a (push x ρ) σ τ (fun _ => c.onto _)
  rw [show (fun i => (push x ρ i).val) = push x.val (fun i => (ρ i).val)
        by funext i;cases i <;> rfl] at h
  exact h

theorem laws : (o.model c).Laws b where
  inhabited := ⟨c.fromCode p⟩
  nz x := fun e => nz x.val (congrArg Subtype.val e)
  inj _ _ e := Subtype.ext (cancel (congrArg Subtype.val e))
  add0 x := Subtype.ext (o.plus _ x.property).1
  addS x y := Subtype.ext ((o.plus _ x.property).2 _ y.property).2
  mul0 x := Subtype.ext (o.times _ x.property).1
  mulS x y := Subtype.ext ((o.times _ x.property).2 _ y.property).2
  ind := by
    intro a ρ σ z step x
    obtain ⟨A,m,e⟩ := o.predicate c a ρ σ
    apply (e x).mp
    refine ind m ((e (o.model c).z).mpr z) ?_ _ x.property
    intro y hy i
    exact (e ((o.model c).s ⟨y,hy⟩)).mpr (step ⟨y,hy⟩ ((e ⟨y,hy⟩).mp i))
  ext _ _ h := Subtype.ext (funext fun x => propext (h x))
  comp := by
    intro h a ρ σ
    obtain ⟨A,m,e⟩ := o.predicate c a ρ σ
    obtain ⟨d,j⟩ := c.codes h m
    exact ⟨c.fromCode d,fun x => (j x.val x.property).trans (e x)⟩
end Ops
end
end Internal.Numbers
#print axioms Internal.Numbers.Ops.laws
