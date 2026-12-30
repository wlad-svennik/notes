import Tests

/- The point language has point parameters and a function symbol for
   each represented unary map. Binders never quantify over such symbols. -/
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]

theorem ml {f : P → P} (h : Map f) : Map (fun x => l (f x)) := comp projL h
theorem mr {f : P → P} (h : Map f) : Map (fun x => r (f x)) := comp projR h
theorem inj {a b c d : P} (e : pair a b = pair c d) : a=c ∧ b=d := by
  exact ⟨by simpa only [left] using congrArg l e,by simpa only [right] using congrArg r e⟩

theorem graphMap {f : P → P} (h : Test (fun z => r z = f (l z))) : Map f := by
  obtain ⟨g,m,s⟩ := select (A := fun x y => y = f x) h
  exact msame m (fun _ => s _ ⟨_,rfl⟩)

theorem interpolate {x y : P} (ne : x ≠ y) (u v : P) :
    ∃ f, Map f ∧ f x = u ∧ f y = v := by
  exact ⟨_,mif (teq input (const x)) (const u) (const v),
    ite_eq_left rfl,ite_eq_right (Ne.symm ne)⟩

namespace Language
inductive Term (P : Type) [World P] where
  | var (i : Nat)
  | param (v : P)
  | unary (f : P → P) (m : Map f) (t : Term P)
  | tuple (a b : Term P)
  | lookup (a b : Term P)

inductive Formula (P : Type) [World P] where
  | eq (a b : Term P)
  | bot
  | imp (a b : Formula P)
  | all (a : Formula P)

def push (v : P) (ρ : Nat → P) : Nat → P
  | 0 => v
  | i+1 => ρ i

def eval (ρ : Nat → P) : Term P → P
  | .var i => ρ i
  | .param v => v
  | .unary f _ t => f (eval ρ t)
  | .tuple a b => pair (eval ρ a) (eval ρ b)
  | .lookup a b => rd (eval ρ a) (eval ρ b)

def holds (ρ : Nat → P) : Formula P → Prop
  | .eq a b => eval ρ a = eval ρ b
  | .bot => False
  | .imp a b => holds ρ a → holds ρ b
  | .all a => ∀ y, holds (push y ρ) a

theorem term (a : Term P) (ρ : P → Nat → P) (m : ∀ i, Map (fun x => ρ x i)) :
    Map (fun x => eval (ρ x) a) := by
  induction a with
  | var i => exact m i
  | param v => exact const v
  | unary _ h _ ih => exact comp h ih
  | tuple _ _ ha hb => exact join ha hb
  | lookup _ _ ha hb => exact read ha hb

theorem test (a : Formula P) (ρ : P → Nat → P) (m : ∀ i, Map (fun x => ρ x i)) :
    Test (fun x => holds (ρ x) a) := by
  induction a generalizing ρ with
  | eq a b => exact teq (term a ρ m) (term b ρ m)
  | bot => exact const (bit (P:=P) False)
  | imp _ _ ha hb => exact timp (ha ρ m) (hb ρ m)
  | all a ih =>
    apply tall (A := fun x y => holds (push y (ρ x)) a)
    apply ih
    rintro (_|i)
    · exact projR
    · exact comp (m i) projL

/-- Variables 0 and 1 denote the output and input. The remaining
    variables are arbitrary parameters. No totality assumption is needed. -/
theorem witnesses (a : Formula P) (ρ : Nat → P) :
    ∃ f, Map f ∧ ∀ x, (∃ y, holds (push y (push x ρ)) a) →
      holds (push (f x) (push x ρ)) a := by
  apply select
  apply test
  rintro (_|_|i)
  · exact projR
  · exact projL
  · exact const _

theorem function (a : Formula P) (ρ : Nat → P) (f : P → P)
    (e : ∀ x y, holds (push y (push x ρ)) a ↔ y = f x) : Map f := by
  obtain ⟨g,m,h⟩ := witnesses a ρ
  exact msame m (fun x => (e x _).mp (h x ⟨_,(e x _).mpr rfl⟩))


end Language
end
end Internal

#print axioms Internal.Language.test
#print axioms Internal.Language.witnesses
#print axioms Internal.Language.function

namespace Internal
open World
variable {P : Type} [World P]

theorem other (x : P) : ∃ y, y ≠ x := by
  by_cases h : p=x
  · exact ⟨q,fun e => sep (P:=P) (h.trans e.symm)⟩
  · exact ⟨p,h⟩

theorem binaryMap {g : P → P → P} (h : Map (fun t => g (l t) (r t)))
    {a b : P → P} (ha : Map a) (hb : Map b) : Map (fun x => g (a x) (b x)) := by
  apply msame (comp h (join ha hb))
  intro x; rw [left,right]

theorem binaryTest {g : P → P → Prop} (h : Test (fun t => g (l t) (r t)))
    {a b : P → P} (ha : Map a) (hb : Map b) : Test (fun x => g (a x) (b x)) := by
  apply tsame (via h (join ha hb))
  intro x; rw [left,right]

end Internal
