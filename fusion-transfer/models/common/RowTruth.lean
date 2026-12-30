import Valuation

/- Prove equality validity once per row, in the order of Points.body.
   Injectivity of encoding makes those checks apply to every possible
   rendering of a permitted row as an ordered premise list. -/
namespace FusionModel
open FusionSequents CountUp
universe u
variable {X : Type u}

theorem decode_unique {Γ Δ p q} (e : encode Γ p = encode Δ q) : Γ=Δ ∧ p=q := by
  have injI {x y z w} (h : I x y = I z w) : x=z ∧ y=w := by
    exact ⟨(Cascade.unI x y).1.symm.trans ((congrArg Cascade.fst h).trans (Cascade.unI z w).1),
      (Cascade.unI x y).2.1.symm.trans ((congrArg Cascade.snd h).trans (Cascade.unI z w).2.1)⟩
  have injA {a b} (h : atom a = atom b) : a=b := Prod.ext (injI h).1 (injI h).2
  induction Γ generalizing Δ with
  | nil =>
    cases Δ with
    | nil => exact ⟨rfl,injA e⟩
    | cons => simp only [encode,atom,E,I] at e; omega
  | cons a Γ ih =>
    cases Δ with
    | nil => simp only [encode,atom,E,I] at e; omega
    | cons b Δ =>
      rw [encode,encode] at e
      obtain ⟨i,j⟩ := injI (Nat.succ.inj e)
      obtain ⟨rfl,h⟩ := ih j
      exact ⟨by rw [injA i],h⟩

def Satisfies (v : Nat → X) (n : Nat) :=
  ∃ Γ r, encode Γ r = n ∧ ((∀ p : Atom, p ∈ Γ → v p.1 = v p.2) → v r.1 = v r.2)

namespace Satisfies
variable {v : Nat → X} {a b c d}
theorem atomEq (e : v a = v b) : Satisfies v (I a b) :=
  ⟨[],(a,b),rfl,fun _ => e⟩
theorem arrow (e : v a = v b → v c = v d) : Satisfies v (E (I a b) (I c d)) :=
  ⟨[(a,b)],(c,d),rfl,fun h => e (h _ List.mem_cons_self)⟩
theorem common (v : Nat → X) (a b c) : Satisfies v (Points.common a b c) :=
  ⟨[(c,a),(b,a)],(b,c),rfl,fun h =>
    (h (b,a) (by simp)).trans (h (c,a) List.mem_cons_self).symm⟩

theorem rows (h : ∀ a b c, 0<c → ∀ n ∈ Gate42.kept a b c, Satisfies v n) :
    Rows v := by
  apply of_equality
  intro a b c hc Γ r i
  obtain ⟨Δ,p,e,m⟩ := h a b c hc _ i
  obtain ⟨rfl,rfl⟩ := decode_unique e
  exact m
end Satisfies

/-- Shrink any assignment to the quotient of the natural-number names by
    equality of assigned values. Only the kernel of the assignment matters. -/
theorem shrink {v : Nat → X} (h : Rows v) (ne : v 0 ≠ v 1) : HasValuation := by
  let s : Setoid Nat := ⟨fun i j => v i = v j,fun _ => rfl,
    fun e => Eq.symm e,fun e f => Eq.trans e f⟩
  let w := Quotient.mk s
  have e (i j) : w i = w j ↔ v i = v j :=
    ⟨fun t => Quotient.exact t,fun t => Quotient.sound t⟩
  refine ⟨Quotient s,w,?_,fun t => ne ((e _ _).mp t)⟩
  intro a b c hc Γ p m g
  have z := h a b c hc Γ p m (fun q i => ⟨(e _ _).mp (g q i).1,(g q i).2⟩)
  exact ⟨(e _ _).mpr z.1,z.2⟩

end FusionModel
#print axioms FusionModel.shrink
