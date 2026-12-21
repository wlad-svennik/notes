import Definable

/- Both arithmetic theories interpret the least definable closed class.
   Uniformity in the parameter is needed when addition is iterated. -/
namespace Internal
open World
class Iteration (P : Type) [World P] where
  reach : (P → P) → P → P → Prop
  start : ∀ {g}, Map g → ∀ a, reach g a a
  step : ∀ {g}, Map g → ∀ a x, reach g a x → reach g a (g x)
  least : ∀ {g}, Map g → ∀ {A : P → Prop}, Test A → ∀ a, A a →
    (∀ x, A x → A (g x)) → ∀ x, reach g a x → A x
  uniform : ∀ {g : P → P → P} {a b}, Map (fun z => g (l z) (r z)) →
    Map a → Map b → Test (fun x => reach (g x) (a x) (b x))

class Subsets (P : Type) [World P] [Iteration P] where
  Y : P → P → Prop
  test : Test (fun z => Y (l z) (r z))
  code : ∀ {g : P → P}, Map g → ∀ a {A : P → Prop}, Test A →
    ∃ e, ∀ x, Iteration.reach g a x → (Y e x ↔ A x)
end Internal
