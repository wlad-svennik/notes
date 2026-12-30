import Schemas

namespace Internal
open World Classical
noncomputable section
variable {P : Type} [World P] [Slices P]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- The graph of every subset uses the same chart. The fields of the
    resulting graphs are therefore covered before we select any witnesses. -/
theorem power (a : V P) : ∃ w, ∀ x, mem x w ↔ ∀ t, mem t x → mem t a := by
  let d := l (rep a)
  obtain ⟨e,b,mb,codes⟩ := storage (l (l d))
  obtain ⟨v,allY⟩ := uniform (smallKid (rep a)) (oneJoint d (fun _ h => kidL h))
  let T (c u : P) := Kid (rep a) u ∧ Sat c (r u)
  let R (c w : P) := Good w ∧ (∀ z, Fld (l w) z → B v z) ∧
    ∀ y, Bel y w ↔ ∃ u, T c u ∧ EqG y u
  have m : Test (fun z => R (l z) (r z)) := by
    unfold R T
    apply tand (tgood projR)
    apply tand
    · graph_test
    apply tall
    apply tiff (tBel projR (mr projL))
    apply tex
    apply tand
    · graph_test
    · exact tEqG (mr projL) projR
  obtain ⟨f,mf,ok⟩ := select (A:=R) m
  have allc (c) : R c (f c) :=
    ok c (allY (X:=T c) (fun _ h => h.1) (tand (tkid (const _) input) (tsat (const _) projR))
      (fun _ h => (valid a).kid h.1))
  let val (c) := obj (f c) (allc c).1
  have rule (c) (y : V P) : mem y (val c) ↔ ∃ u, T c u ∧ EqG (rep y) u :=
    mem_obj.trans ((allc c).2.2 _)
  have sub (c) (y) (h : mem y (val c)) : mem y a := by
    obtain ⟨u,⟨i,_⟩,j⟩ := (rule _ _).mp h
    exact ⟨u,i,j⟩
  have joint : Joint (fun z => ∃ i, B e i ∧ z=f (b i)) := by
    apply (bound v).mono
    rintro u ⟨_,⟨i,_,rfl⟩,g⟩
    exact (allc _).2.1 _ g
  obtain ⟨w,t⟩ := rangeV (bound e) (tb (const _) input) (comp mf mb)
    (fun i _ => (allc (b i)).1) joint
  refine ⟨w,fun x => (t x).trans ?_⟩
  constructor
  · rintro ⟨i,_,rfl⟩; exact sub (b i)
  · intro sx
    obtain ⟨i,j,c⟩ := codes (fun u => Bel (pair d u) (rep x))
      (tBel (join (const _) input) (const _))
    have same (u) (k : Kid (rep a) u) : Sat (b i) (r u) ↔ Bel u (rep x) := by
      obtain ⟨y,h,rfl⟩ := k
      rw [right,c]
      exact ⟨And.right,fun q => ⟨h.1.1,q⟩⟩
    refine ⟨i,j,ext x (val (b i)) ?_⟩
    intro y
    rw [rule]
    constructor
    · intro hy
      obtain ⟨u,k,eq⟩ := (show Bel (rep y) (rep a) from sx y hy)
      exact ⟨u,⟨k,(same u k).mpr (Bel.resp hy eq (EqG.refl _))⟩,eq⟩
    · rintro ⟨u,⟨g,h⟩,t⟩
      exact ((same u g).mp h).resp t.symm (EqG.refl _)
end
end Internal
#print axioms Internal.power
