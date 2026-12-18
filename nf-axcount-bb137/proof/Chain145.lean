import RevRisingQuot

/-! One congruence is extended at a time. Finite satisfiability alone would
not justify taking a union of independently chosen congruences. -/
namespace RevRising145
open RevRising
variable {V : Type} {s : Sig V}

structure Stage (s : Sig V) where
  rel : V → V → Prop
  cong : Cong s rel
  laws : Laws s rel
  sep : ¬rel (eye s) (K s (eye s))

namespace Stage
theorem extend (v : Stage s) (a : V × V) :
    ∃ w : Stage s, Below v.rel w.rel ∧ Split s w.rel a.1 a.2 := by
  have proper : Proper v.rel := fun h => v.sep (h _ _)
  obtain ⟨U,i,c,e,_,h,z⟩ := RevRising.finite v.cong v.laws proper [a]
  exact ⟨⟨U,c,e,h⟩,i,z a (List.mem_singleton.mpr rfl)⟩

variable (v : Stage s) (p : Nat → V × V)
noncomputable def chain : Nat → Stage s :=
  Nat.rec v (fun i w => (w.extend (p i)).choose)

theorem next (i : Nat) :
    Below (v.chain p i).rel (v.chain p (i+1)).rel ∧
      Split s (v.chain p (i+1)).rel (p i).1 (p i).2 :=
  ((v.chain p i).extend (p i)).choose_spec

theorem mono {i j : Nat} (h : i ≤ j) :
    Below (v.chain p i).rel (v.chain p j).rel := by
  induction h with
  | refl => exact fun _ _ e => e
  | step _ ih => exact fun _ _ e => (v.next p _).1 (ih e)

def lim (x y : V) := ∃ i, (v.chain p i).rel x y

theorem coherent : Cong s (v.lim p) where
  refl x := ⟨0,v.cong.refl x⟩
  sym := by
    rintro _ _ ⟨i,h⟩
    exact ⟨i,(v.chain p i).cong.sym h⟩
  tr := by
    rintro _ _ _ ⟨i,h⟩ ⟨j,k⟩
    exact ⟨max i j,(v.chain p (max i j)).cong.tr
      (v.mono p (Nat.le_max_left i j) h) (v.mono p (Nat.le_max_right i j) k)⟩
  ap := by
    rintro _ _ _ _ ⟨i,h⟩ ⟨j,k⟩
    exact ⟨max i j,(v.chain p (max i j)).cong.ap
      (v.mono p (Nat.le_max_left i j) h) (v.mono p (Nat.le_max_right i j) k)⟩

def union : Stage s where
  rel := v.lim p
  cong := v.coherent p
  laws := v.laws.weaken (fun _ _ h => ⟨0,h⟩)
  sep := by
    rintro ⟨i,h⟩
    exact (v.chain p i).sep h

theorem total (surj : ∀ a b, ∃ i, p i = (a,b)) :
    ∀ a b, Split s (v.union p).rel a b := by
  intro a b
  obtain ⟨i,e⟩ := surj a b
  have h := (v.next p i).2
  rw [e] at h
  rcases h with h|h
  · exact Or.inl ⟨i+1,h⟩
  · exact Or.inr (fun u w => ⟨i+1,h u w⟩)

theorem saturate (surj : ∀ a b, ∃ i, p i = (a,b)) :
    ∃ w : Stage s, Below v.rel w.rel ∧ ∀ a b, Split s w.rel a b :=
  ⟨v.union p,fun _ _ h => ⟨0,h⟩,v.total p surj⟩
#print axioms saturate
end Stage
end RevRising145
