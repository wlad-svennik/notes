import FiniteSplitCertificate

/-!
# Algebraic steps in the Counting and Cantorian Sets transfers

R. Gutin, 14 December 2026.

These are the finite algebraic implications in §§5.1 and 6.1 of the numerical
independence draft.  They work modulo the application congruence `R`.  No
congruence assumption is made for the separating-witness operation `s.h`.
The model interpretations and their arithmetization are separate obligations.
-/

namespace Rising

variable {A : Type} {s : Sig A} {R : A → A → Prop}

/-- The tester term respects the application congruence. -/
theorem tester_congr (c : Cong s R) (e : Laws s R)
    {x x' y y' : A} (hx : R x x') (hy : R y y') :
    R (T s x y) (T s x' y') :=
  c.ap (c.ap (c.refl s.j) (kcon c e hx)) hy

/-- A unary operation with the stated tester action necessarily respects `R`.
The proof uses one separating witness, with no witness-congruence axiom. -/
theorem H_congr (c : Cong s R) (e : Laws s R) (H : A → A)
    (action : ∀ x y, R (s.f (H x) y) (T s y x))
    {x x' : A} (h : R x x') : R (H x) (H x') := by
  apply witness c e
  exact c.tr (action x _) (c.tr (tester_congr c e (c.refl _) h)
    (c.sym (action x' _)))

/-- The two Counting equations produce an element in the range of `F` that
cannot be the `F`-image of any element in that range, even modulo `R`. -/
theorem counting_cancel_and_gap
    (c : Cong s R) (proper : Proper R) (F p : A)
    (step : ∀ x y, R (s.f (s.f F (s.f F x)) y) (s.f F x))
    (identity : ∀ y, R (s.f (s.f F p) y) y) :
    (∀ x, R (s.f (s.f F (s.f F x)) p) (s.f F x)) ∧
    ∃ t, (∃ v, R (s.f F v) t) ∧
      ∀ x, (∃ a, R (s.f F a) x) → ¬ R (s.f F x) t := by
  refine ⟨fun x => step x p, s.f F p, ⟨p, c.refl _⟩, ?_⟩
  intro x hx bad
  obtain ⟨a, ha⟩ := hx
  have collapsed : R (s.f F (s.f F a)) (s.f F p) :=
    c.tr (c.ap (c.refl F) ha) bad
  have constant (y : A) : R (s.f F a) y :=
    c.tr (c.sym (step a y))
      (c.tr (c.ap collapsed (c.refl y)) (identity y))
  exact proper (fun u v => c.tr (c.sym (constant u)) (constant v))

/-- The `R` and `P` terms in the Cantorian Sets readback test. -/
def readR (H : A → A) (v x : A) : A := s.f v (H x)

def readP (j v x : A) : A := s.f v (s.f (s.f x v) j)

def readRPR (H : A → A) (j v x : A) : A :=
  readR (s := s) H v (readP (s := s) j v (readR (s := s) H v x))

/-- The single universally closed positive CS equation of the draft. -/
def DiagonalEquation (H : A → A) (j : A) : Prop :=
  ∀ v x,
    let w := s.h v v
    let d := s.f v (s.f w j)
    R (s.f (T s (readRPR (s := s) H j v d) d) (s.f v x))
      (s.f w (H x))

/-- Readback implication expressed modulo the relation, before quotienting. -/
def ReadbackLaw (H : A → A) (j : A) : Prop :=
  ∀ v, ∃ u w, ∀ x,
    R (readRPR (s := s) H j v (s.f v u)) (s.f v u) →
    R (s.f w (H x)) (s.f v x)

/-- The diagonal witness gives the CS local law.  The witnesses are explicit:
`w = s.h v v` and `u = w j`.  They need not be chosen coherently across
equivalent representatives of `v`. -/
theorem diagonal_readback
    (c : Cong s R) (e : Laws s R) (H : A → A) (j : A)
    (diagonal : DiagonalEquation (s := s) (R := R) H j) :
    ReadbackLaw (s := s) (R := R) H j := by
  intro v
  refine ⟨s.f (s.h v v) j, s.h v v, ?_⟩
  intro x hit
  have tester := tester_congr c e hit (c.refl (s.f v (s.f (s.h v v) j)))
  exact c.tr (c.sym (diagonal v x))
    (c.tr (c.ap tester (c.refl (s.f v x))) (e.diag _ _))

/-- The diagonal equation survives any enlargement of the relation.
The operations and all raw representatives stay fixed. -/
theorem DiagonalEquation.weaken {U : A → A → Prop}
    {H : A → A} {j : A}
    (diagonal : DiagonalEquation (s := s) (R := R) H j)
    (inclusion : Below R U) :
    DiagonalEquation (s := s) (R := U) H j :=
  fun v x => inclusion (diagonal v x)

#print axioms tester_congr
#print axioms H_congr
#print axioms counting_cancel_and_gap
#print axioms diagonal_readback
#print axioms DiagonalEquation.weaken

end Rising
