import Maximal
import Definable

namespace Internal
open World
class Slices (P : Type) [World P] : Prop where
  store : ∀ {f : P → P}, Map f → ∃ d, Slice.Stores rd Map f d
end Internal

namespace FusionModel.Sep
noncomputable section
variable (s : Sep)
def image : Descend.Image s.P :=
  ⟨s.π,s.onto,s.lift,s.pr,s.point,fun _ _ => rfl⟩
theorem uniform (f : s.P → s.P) (hf : s.Map f) :
    ∃ d, Slice.Stores s.read s.Map f d :=
  s.image.uniformOfSimple s.simple s.separated f hf
theorem slices : @Internal.Slices s.P s.world :=
  @Internal.Slices.mk s.P s.world (fun h => s.uniform _ h)
end
end FusionModel.Sep
#print axioms FusionModel.Sep.uniform
