import Schemas
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]
variable [Slices P]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


theorem power (a : V P) : ∃ w, ∀ x, mem x w ↔ ∀ t, mem t x → mem t a := by
  obtain ⟨e,codes⟩ := storage (smallKid (rep a))
  let T (c u : P) := Kid (rep a) u ∧ Sat c u
  let R (c b : P) := Good b ∧ ∀ y, Bel y b ↔ ∃ u, T c u ∧ EqG y u
  have m : Test (fun z => R (l z) (r z)) := by
    unfold R T
    apply tand (tgood projR)
    apply tall
    apply tiff (tBel projR (mr projL))
    apply tex
    apply tand
    · graph_test
    · exact tEqG (mr projL) projR
  obtain ⟨f,mf,ok⟩ := select (A:=R) m
  have allc (c) : R c (f c) := by
    apply ok
    exact bundle (X:=T c) ((smallKid (rep a)).mono (fun _ i => i.1))
      (tand (tkid (const _) input) (tsat (const _) input)) (fun _ i => (valid a).kid i.1)
  let val (c) := obj (f c) (allc c).1
  have rule (c) (y : V P) : mem y (val c) ↔ ∃ u, T c u ∧ EqG (rep y) u :=
    mem_obj.trans ((allc c).2 _)
  have sub (c) (y) (h : mem y (val c)) : mem y a := by
    obtain ⟨u,⟨i,_⟩,j⟩ := (rule _ _).mp h
    exact ⟨u,i,j⟩
  obtain ⟨w,d⟩ := rangeV (bound e) (tb (const _) input) mf (fun c _ => (allc c).1)
  refine ⟨w,fun x => (d x).trans ?_⟩
  constructor
  · rintro ⟨c,_,rfl⟩; exact sub c
  · intro sx
    obtain ⟨c,i,j⟩ := codes (fun u => Kid (rep a) u ∧ Bel u (rep x))
      (tand (tkid (const _) input) (tBel input (const _))) (fun _ h => h.1)
    refine ⟨c,i,ext x (val c) ?_⟩
    intro y
    rw [rule]
    constructor
    · intro hy
      obtain ⟨u,k,eq⟩ := (show Bel (rep y) (rep a) from sx y hy)
      exact ⟨u,⟨k,(j u).mpr ⟨k,Bel.resp hy eq (EqG.refl _)⟩⟩,eq⟩
    · rintro ⟨u,⟨_,h⟩,v⟩
      exact ((j u).mp h).2.resp v.symm (EqG.refl _)
#print axioms power

end
end Internal
