import Std
/-!
The rule X only permits positive anchors. A right projection on a pair
gives a positive name e(x) for every point, including zero.
-/
namespace Z2Initial

theorem prefix_leg (E : Nat → Nat → Prop) (ap : Nat → Nat → Nat)
    (P : Nat → Nat) (k : Nat)
    (X : ∀ {c a b}, 0 < c → E c a → E c b → E a b)
    (act : ∀ {a b}, 0 < b → E a b → ∀ f, E (ap f a) (ap f b))
    (pp : ∀ a, 0 < P a) (pk : ∀ a, 0 < ap k a)
    (prefixEq : ∀ a, E (ap k a) (P a))
    {a b} (p : 0 < b) (e : E a b) : E (P a) (P b) := by
  have t := X (pk a) (prefixEq a) (act p e k)
  have r := X (pk a) (prefixEq a) (prefixEq a)
  exact X (pk b) (X (pp a) t r) (prefixEq b)

structure Raw where
  eqv : Nat → Nat → Prop
  app : Nat → Nat → Nat
  pair : Nat → Nat → Nat
  right : Nat
  x : ∀ {c a b}, 0 < c → eqv c a → eqv c b → eqv a b
  act : ∀ {a c}, 0 < c → eqv a c → ∀ b, eqv (app b a) (app b c)
  leg : ∀ {a b}, 0 < b → eqv a b → eqv (pair 1 a) (pair 1 b)
  project : ∀ a, eqv (app right (pair 1 a)) a
  pp : ∀ a, 0 < pair 1 a
  pa : ∀ a, 0 < app right (pair 1 a)

namespace Raw
variable (m : Raw)
def name (x) := m.app m.right (m.pair 1 x)
theorem refl (x) : m.eqv x x := m.x (m.pa x) (m.project x) (m.project x)
theorem sympos {a b} (p : 0 < a) (e : m.eqv a b) : m.eqv b a :=
  m.x p e (m.refl a)
theorem liftpos {a b} (p : 0 < b) (e : m.eqv a b) : m.eqv (m.name a) (m.name b) :=
  m.act (m.pp b) (m.leg p e) m.right
theorem lift {a b} (e : m.eqv a b) : m.eqv (m.name a) (m.name b) := by
  by_cases h : 0 < b
  · exact m.liftpos h e
  by_cases k : 0 < a
  · exact m.sympos (m.pa b) (m.liftpos k (m.sympos k e))
  have d : a = b := by omega
  subst b
  exact m.refl _
theorem lower {a b} (e : m.eqv (m.name a) (m.name b)) : m.eqv a b :=
  m.x (m.pa b) (m.x (m.pa a) e (m.project a)) (m.project b)
theorem symm {a b} (e : m.eqv a b) : m.eqv b a :=
  m.lower (m.sympos (m.pa a) (m.lift e))
theorem trans {a b c} (e : m.eqv a b) (u : m.eqv b c) : m.eqv a c :=
  m.lower (m.x (m.pa b) (m.symm (m.lift e)) (m.lift u))
theorem equivalence : Equivalence m.eqv :=
  ⟨m.refl,m.symm,m.trans⟩
theorem action {a b} (e : m.eqv a b) (f) : m.eqv (m.app f a) (m.app f b) := by
  by_cases h : 0 < b
  · exact m.act h e f
  by_cases k : 0 < a
  · exact m.symm (m.act k (m.symm e) f)
  have d : a = b := by omega
  subst b
  exact m.refl _
/-- Pairing of raw representatives with the first component made positive. -/
theorem pair_action
    (first : ∀ {a b}, 0 < a → m.eqv a b → ∀ x, m.eqv (m.pair a x) (m.pair b x))
    (second : ∀ {x y}, m.eqv x y → ∀ a, 0 < a → m.eqv (m.pair a x) (m.pair a y))
    {a b x y} (e : m.eqv a b) (h : m.eqv x y) :
    m.eqv (m.pair (m.name a) x) (m.pair (m.name b) y) :=
  m.trans (first (m.pa a) (m.lift e) x) (second h _ (m.pa b))
#print axioms equivalence
#print axioms action
end Raw
end Z2Initial
