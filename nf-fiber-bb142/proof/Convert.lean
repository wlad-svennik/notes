import RisingQuot

namespace Rising

/-- Decode the single reader into the original masked fiber reader.
The second application of the same test makes this conversion independent
of the value of a failed comparison. -/
theorem oldReader {V : Type} (m : Sig V) (e : Laws m Eq) (spl : Total m)
    (H : V → V) (g : V) (act : ∀ x y, m.f (H x) y = T m y x)
    (gen : ∀ c t x, m.f (m.f (m.f g c) t) x = m.f (m.f c (H x)) (m.f t x))
    (s u w : V)
    (hw : ∀ x, m.f (m.f (H (m.f s u)) (m.f s (H (m.f s x)))) (m.f s x) =
      m.f w (H (m.f s x))) :
    ∃ r, ∀ x, m.f (m.f (H (m.f s u)) (m.f s (H (m.f s x)))) (m.f (m.f s x) s) =
      m.f r x := by
  let c := comp m (H (m.f s u)) s
  let t := m.f (m.f g w) (K m s)
  refine ⟨comp m (m.f (m.f g c) t) s, ?_⟩
  intro x
  unfold c t
  rw [cl e,gen,cl e,gen,e.k,← hw x,act]
  rcases spl (m.f s (H (m.f s x))) (m.f s u) with h | h
  · rw [h,e.diag,e.diag,e.diag]
  · exact h _ _

#print axioms oldReader
end Rising
