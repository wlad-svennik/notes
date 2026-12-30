import Maximal
import Definable
namespace Internal
open World
class Twice (P : Type) [World P] : Prop where
  store : ∀ {f : P → P}, Map f → ∃ d, ∀ y, rd d (rd d y) = f (rd d y)
end Internal
namespace FusionModel.Sep
theorem twice (s : Sep) : @Internal.Twice s.P s.world := by
  refine @Internal.Twice.mk s.P s.world ?_
  rintro f ⟨a,_,e⟩
  refine ⟨s.π (Points.pt (Points.Q a)),?_⟩
  intro y
  obtain ⟨b,rfl⟩ := s.onto y
  rw [← funext e]
  exact congrArg s.π (Points.storagePoint a b)
end FusionModel.Sep
#print axioms FusionModel.Sep.twice
