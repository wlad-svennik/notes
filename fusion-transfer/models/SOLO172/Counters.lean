import Ordering
namespace PointModel
open RawModel Gate42
noncomputable section
open Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
variable (n : ¬ Generated 2)

/-- Binary tests can be applied to any pair of represented functions. -/
def binaryTest (P : V n → V n → Prop) :=
  ∀ {f g}, rep n f → rep n g → test n (fun t => P (f t) (g t))

theorem binary_of_code {P : V n → V n → Prop} (F)
    (t : test n F) (e : ∀ x y, F (code n x y) ↔ P x y) : binaryTest n P := by
  intro f g a b
  have q := testPre n t (pairRep n (pairRep n a a) b)
  exact testIff n (fun s => e (f s) (g s)) q

def first (u : V n) := left n (left n u)
theorem first_code (x y) : first n (code n x y) = x := (model n).fst _ _
theorem second_code (x y) : U n (code n x y) = y := (model n).snd _ _
theorem firstRep : rep n (first n) := composition n (f:=left n) (g:=left n) (leftRep n) (leftRep n)
theorem secondRep : rep n (U n) := represented n 1
theorem HRep {g} (a : rep n g) : rep n (fun t => H n (g t)) :=
  rRep n (constant n (mk n pt)) a
theorem bind {P : V n → V n → Prop} (p : binaryTest n P) :
    test n (fun t => ∃ y, P t y) := by
  have h := testExists n (p (firstRep n) (secondRep n))
  exact testIff n (fun t => by simp only [first_code,second_code]) h

variable (cut lt : V n → V n → Prop)
def eligible (s t : V n) := cut s (H n t) ∧ R n s t = H n t
def wins (s t : V n) := eligible n cut s t ∧
  ¬ ∃ u, eligible n cut s u ∧ lt (H n t) (H n u)

theorem eligTest (c : binaryTest n cut) : binaryTest n (eligible n cut) := by
  intro f g a b
  exact testAnd n (c a (HRep n b)) (testEq n (rRep n a b) (HRep n b))

theorem winsTest (c : binaryTest n cut) (l : binaryTest n lt) :
    binaryTest n (wins n cut lt) := by
  intro f g a b
  apply testAnd n (eligTest n cut c a b)
  apply testNot n
  apply bind n (P := fun s u => eligible n cut (f s) u ∧ lt (H n (g s)) (H n u))
  intro i j p q
  exact testAnd n (eligTest n cut c (composition n a p) q)
    (l (HRep n (composition n b p)) (HRep n q))

theorem chooseWin (c : binaryTest n cut) (l : binaryTest n lt) :
    ∃ f, rep n f ∧ ∀ s, (∃ t, wins n cut lt s t) → wins n cut lt s (f s) := by
  obtain ⟨f,good,e⟩ := skolem n (winsTest n cut lt c l (firstRep n) (secondRep n))
  refine ⟨f,good,?_⟩
  simpa only [first_code,second_code] using e

/-- No represented family of cuts with a maximal eligible value at each
    nonempty sample can eventually include a higher value than every
    candidate. The indices are H-values, so no sequence of chosen lifts is
    needed. Internal finite initial segments have the maximum property. -/
theorem no_counter (c : binaryTest n cut) (l : binaryTest n lt)
    (maximal : ∀ s, (model n).S s → (∃ t, eligible n cut s t) → ∃ t, wins n cut lt s t)
    (next : ∀ v, ∃ u, lt v (H n u) ∧ (model n).Large (fun s => cut s (H n u))) :
    False := by
  obtain ⟨f,g,p⟩ := chooseWin n cut lt c l
  obtain ⟨v,k⟩ := (model n).concentration f (storage n f g)
  obtain ⟨u,b,t⟩ := next v
  apply (model n).proper
  apply (model n).lift ((model n).inter k ((model n).inter t ((model n).frequent u)))
  intro s hs h
  have e : eligible n cut s u := h.2
  obtain ⟨a,w⟩ := p s (maximal s hs ⟨u,e⟩)
  have eq : H n (f s) = v := a.2.symm.trans h.1
  exact w ⟨u,e,eq.symm ▸ b⟩
end
#print axioms winsTest
#print axioms chooseWin
#print axioms no_counter
end PointModel
