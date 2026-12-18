import SwapGraph
set_option autoImplicit false
open Classical FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFFn NFFn.NF188Finite
namespace CompactCount
open Swap
noncomputable section
variable {V : Type} [SetStructure V] [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]
theorem swapKit (a : Cascade.Algebra V) (ha : a.f = oldApp)
    (hk : a.k = oldK) (N : Field V) :
    ∃ p f, (∀ x, a.f p (a.f p x)=x) ∧ a.f p a.e=a.e ∧
      (∀ x, a.f f (a.f f x)=a.f p (a.k (a.f f x))) ∧
      (∀ x, a.f p x ≠ a.e → (∀ u, a.f p x ≠ a.k u) → a.f f x=a.e) ∧
      (∀ x, a.f f x = a.e ∨ a.f f x = a.f p (a.k x)) := by
  obtain ⟨p,hp⟩ := getP a ha hk N
  obtain ⟨f,hf⟩ := getF a ha hk N p
  have pe : a.f p a.e = a.e :=
    (hp _ _).mpr (Or.inr ⟨fun ⟨y,h⟩ => adj_off a N y h,rfl⟩)
  have next {x y} (h : Jump a N x y) : ∃ z, Jump a N y z := by
    rcases h with ⟨_,rfl⟩ | ⟨n,hn,_,rfl⟩
    · exact ⟨_,Or.inr ⟨_,N.start,rfl,rfl⟩⟩
    · exact ⟨_,Or.inr ⟨_,N.step n hn,rfl,rfl⟩⟩
  have agree (y : V) (hy : y = a.e ∨ ∃ x, Jump a N x y) :
      a.f f y = a.f p (a.k y) := by
    have eligible : ∃ z, Eligible a N p y z := by
      rcases hy with rfl|⟨x,h⟩
      · exact ⟨_,Or.inl ⟨rfl,rfl⟩,Or.inl rfl⟩
      · obtain ⟨z,hz⟩ := next h
        exact ⟨z,hz,Or.inr ⟨x,(hp _ _).mpr (Or.inl (Or.inr ⟨x,rfl,h⟩))⟩⟩
    obtain ⟨z,hz⟩ := eligible
    exact ((hf _ z).mpr (Or.inl hz)).trans
      ((hp _ z).mpr (Or.inl (Or.inl ⟨y,rfl,hz.1⟩))).symm
  refine ⟨p,f,?_,pe,?_,?_,?_⟩
  · intro x
    rcases (hp x _).mp rfl with h | ⟨_,h⟩
    · exact (hp _ _).mpr (Or.inl h.symm)
    · rw [h]
      exact h
  · intro x
    apply agree
    rcases (hf x _).mp rfl with h | ⟨_,h⟩
    · exact Or.inr ⟨x,h.1⟩
    · exact Or.inl h
  · intro x h k
    refine (hf _ _).mpr (Or.inr ⟨?_,rfl⟩)
    rintro ⟨y,_,rfl|⟨u,eq⟩⟩
    · exact h pe
    · exact k _ eq
  · intro x
    rcases (hf x _).mp rfl with h | ⟨_,h⟩
    · right
      exact ((hp (a.k x) (a.f f x)).mpr (Or.inl (Or.inl ⟨x,rfl,h.1⟩))).symm
    · exact Or.inl h
end
end CompactCount
#print axioms CompactCount.swapKit
