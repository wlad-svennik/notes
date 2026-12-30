import CantorAxioms

namespace JensenNFU
/-- An internal injection into the singleton image suffices for a singleton graph. -/
def InjectionSets {V : Type} (mem : V → V → Prop) : Prop :=
  ∀ X, (∃ f, (∀ a, mem a X → ∃ b, mem b X ∧ SingRel mem f a b) ∧
    ∀ a, mem a X → ∀ c, mem c X → ∀ b, mem b X → ∀ d, mem d X →
      SingRel mem f a b → SingRel mem f c d → (a = c ↔ b = d)) →
    IsStronglyCantorian mem X
end JensenNFU
