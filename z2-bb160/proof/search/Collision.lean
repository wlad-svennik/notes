import Arithmetic160

/- In the trial Q(a)=[0,E(a,0)] and L=[0,E(1,0)]. These two tags coincide
   at a=1. The following obstruction concerns the main interpretation. -/
namespace Z160.World
variable (m : World)

theorem range_proper : ¬ ∀ x, m.pure x := by
  intro full
  have d : m.Test (fun x => ¬ m.read x (m.s x)) :=
    m.neg (m.mem m.input (m.sD m.input))
  obtain ⟨f,hf,mark⟩ := m.mark d
  obtain ⟨k,store⟩ := m.store hf
  obtain ⟨t,a,b⟩ := m.s_eq (full k)
  have eq : m.val k (m.s k) = f k := by rw [b,store,a]
  have bad : f k = m.z ↔ ¬ m.val k (m.s k) = m.z := mark k
  rw [eq] at bad
  exact (bad.mp (bad.mpr (fun h => bad.mp h h))) (bad.mpr (fun h => bad.mp h h))

/-- The image condition from row J at function name 1 rules out the
    left projection as its quantifier. P is the unmodified pair operation. -/
theorem projection_ne_quantifier (P : m.D → m.D → m.D) (L Q1 : m.D → m.D)
    (left : ∀ x y, L (P x y) = x)
    (pick : ∀ t, ∃ y, Q1 t = m.H (m.H (P t y))) : L ≠ Q1 := by
  rintro rfl
  apply m.range_proper
  intro x
  obtain ⟨y,a⟩ := pick (P x m.z)
  exact ⟨_,a.symm.trans (left x m.z)⟩

def trialQ (a : Nat) := Gate42.pn 0 (CountUp.E a 0)
def trialL := Gate42.pn 0 (CountUp.E 1 0)

theorem shared_tag : trialQ 1 = 41 ∧ trialL = 41 := by decide

theorem trial_fails (P : m.D → m.D → m.D) (act : Nat → m.D → m.D)
    (left : ∀ x y, act trialL (P x y) = x)
    (pick : ∀ t, ∃ y, act (trialQ 1) t = m.H (m.H (P t y))) : False :=
  m.projection_ne_quantifier P (act trialL) (act (trialQ 1)) left pick rfl

#print axioms shared_tag
#print axioms trial_fails
#print axioms range_proper
#print axioms projection_ne_quantifier
end Z160.World
