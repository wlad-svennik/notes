import Definable
namespace Internal
open World
class Twice (P : Type) [World P] : Prop where
  store : ∀ {f : P → P}, Map f → ∃ d, ∀ y, rd d (rd d y) = f (rd d y)
end Internal
