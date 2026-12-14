import Rising

/-!
# Finite tester certificates for congruence splitting

R. Gutin, 14 December 2026.

This refines `Rising.finite`: the enlarged relation is represented by a finite
list of testers, rather than an existentially quantified relation.  Every tester
comes from an input pair, and there are at most as many testers as input pairs.
`Rising.express` then expresses the relation using one quantification over finite
lists.  This is the algebraic ingredient needed for arithmetizing finite splits.

This file proves the ingredient in Lean.  It does not assert that a translation
of this proof into PA or EFA has been mechanically checked.
-/

namespace Rising

variable {A : Type} {s : Sig A} {R : A → A → Prop}

theorem close_append (xs ys : List A) :
    close s R (xs ++ ys) = close s (close s R ys) xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change EquivAt s (close s R (xs ++ ys)) t =
      EquivAt s (close s (close s R ys) xs) t
    rw [ih]

/-- All conditions for a finite tester list.  The membership clause prevents
an unspecified or arbitrarily large tester from entering the certificate. -/
structure TesterCertificate (pairs : List (A × A)) (tests : List A) : Prop where
  length_le : tests.length ≤ pairs.length
  source : ∀ t ∈ tests, ∃ p ∈ pairs, t = T s p.1 p.2
  inclusion : Below R (close s R tests)
  congruence : Cong s (close s R tests)
  laws : Laws s (close s R tests)
  proper : Proper (close s R tests)
  distinguished : ¬ close s R tests (eye s) (K s (eye s))
  splits : ∀ p ∈ pairs, Split s (close s R tests) p.1 p.2

/-- The finite-split construction has a finite, input-bounded representation.
Its classical branch chooses whether to add one designated tester; it never
assumes a procedure deciding properness. -/
theorem finite_tester_certificate
    (c : Cong s R) (e : Laws s R) (h : Proper R)
    (pairs : List (A × A)) :
    ∃ tests : List A, TesterCertificate (s := s) (R := R) pairs tests := by
  classical
  induction pairs generalizing R with
  | nil =>
    refine ⟨[], ?_⟩
    exact ⟨Nat.le_refl 0, by simp, fun _ _ p => p, c, e, h,
      distinct c e h, by simp⟩
  | cons p pairs ih =>
    by_cases z : ∀ a b, EquivAt s R (T s p.1 p.2) a b
    · obtain ⟨tests, cert⟩ := ih c e h
      refine ⟨tests, ?_⟩
      refine ⟨Nat.le_trans cert.length_le (Nat.le_succ _), ?_,
        cert.inclusion, cert.congruence, cert.laws, cert.proper,
        cert.distinguished, ?_⟩
      · intro t ht
        obtain ⟨q, hq, rfl⟩ := cert.source t ht
        exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inr (fun a b => cert.inclusion (splitIf c e _ _ z a b))
        · exact cert.splits q hq
    · have inc := incl c (T s p.1 p.2)
      obtain ⟨tests, cert⟩ := ih (expand c e p.1 p.2) (e.weaken inc) z
      have eqclose : close s R (tests ++ [T s p.1 p.2]) =
          close s (EquivAt s R (T s p.1 p.2)) tests := by
        rw [close_append]
        rfl
      refine ⟨tests ++ [T s p.1 p.2], ?_⟩
      constructor
      · simpa using Nat.succ_le_succ cert.length_le
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨q, hq, rfl⟩ := cert.source t ht
          exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
        · have ht' : t = T s p.1 p.2 := by simpa using ht
          exact ⟨p, List.mem_cons_self, ht'⟩
      · rw [eqclose]
        exact fun _ _ v => cert.inclusion (inc v)
      · rw [eqclose]
        exact cert.congruence
      · rw [eqclose]
        exact cert.laws
      · rw [eqclose]
        exact cert.proper
      · rw [eqclose]
        exact cert.distinguished
      · rw [eqclose]
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl (cert.inclusion (force c e _ _))
        · exact cert.splits q hq

/-- A relation represented by a single finite-list formula. -/
def encodedRelation (tests : List A) (x y : A) : Prop :=
  ∀ arguments : List A, arguments.length = tests.length →
    R (wrap s tests arguments x) (wrap s tests arguments y)

theorem encodedRelation_eq_close (tests : List A) :
    encodedRelation (s := s) (R := R) tests = close s R tests := by
  funext x y
  exact propext (express tests x y).symm

/-- The certificate's properties hold for the single finite-list formula,
not merely for a higher-order, recursively chosen relation. -/
theorem finite_encoded_certificate
    (c : Cong s R) (e : Laws s R) (h : Proper R)
    (pairs : List (A × A)) :
    ∃ tests : List A,
      tests.length ≤ pairs.length ∧
      (∀ t ∈ tests, ∃ p ∈ pairs, t = T s p.1 p.2) ∧
      Below R (encodedRelation (s := s) (R := R) tests) ∧
      Cong s (encodedRelation (s := s) (R := R) tests) ∧
      Laws s (encodedRelation (s := s) (R := R) tests) ∧
      Proper (encodedRelation (s := s) (R := R) tests) ∧
      ¬ encodedRelation (s := s) (R := R) tests (eye s) (K s (eye s)) ∧
      ∀ p ∈ pairs, Split s (encodedRelation (s := s) (R := R) tests) p.1 p.2 := by
  obtain ⟨tests, cert⟩ := finite_tester_certificate c e h pairs
  refine ⟨tests, ?_⟩
  rw [encodedRelation_eq_close]
  exact ⟨cert.length_le, cert.source, cert.inclusion, cert.congruence,
    cert.laws, cert.proper, cert.distinguished, cert.splits⟩

/-- Arbitrary banks of positive equations survive the construction.  The index
type can itself contain all numerical parameters of an equation schema. -/
theorem TesterCertificate.preserves_equations
    {pairs : List (A × A)} {tests : List A}
    (cert : TesterCertificate (s := s) (R := R) pairs tests)
    {Index : Type} (left right : Index → A)
    (equations : ∀ i, R (left i) (right i)) :
    ∀ i, encodedRelation (s := s) (R := R) tests (left i) (right i) := by
  rw [encodedRelation_eq_close]
  exact fun i => cert.inclusion (equations i)

#print axioms finite_tester_certificate
#print axioms encodedRelation_eq_close
#print axioms finite_encoded_certificate
#print axioms TesterCertificate.preserves_equations

end Rising
