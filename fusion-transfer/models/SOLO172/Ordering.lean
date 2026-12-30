import Comprehension
namespace PointModel
open RawModel Gate42
noncomputable section
open Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
variable (n : ¬ Generated 2)
theorem testIff {P Q} (e : ∀ t, P t ↔ Q t) (h : test n P) : test n Q := by
  obtain ⟨a,b,g,f,k⟩ := h
  exact ⟨a,b,g,f,fun t => (e t).symm.trans (k t)⟩
theorem testOr {P Q} (h : test n P) (k : test n Q) : test n (fun t => P t ∨ Q t) :=
  testIff n (fun x => by by_cases a : P x <;> simp [a]) (testNot n (testAnd n (testNot n h) (testNot n k)))
theorem testPt (x : V n) : test n (fun y => y = x) :=
  testEq n (identity n) (constant n x)
theorem least {P} (h : test n P) (w : ∃ v, P v) :
    ∃ u, P u ∧ ∀ v, P v → le n u v := by
  obtain ⟨v,k⟩ := w
  have g := branch n h (identity n) (constant n v)
  obtain ⟨f,_,m⟩ := minimize n (composition n g (represented n 1))
  obtain ⟨⟨s,e⟩,a⟩ := m v
  have get (x : V n) : ev n 1 (code n v x) = x := (model n).snd v x
  rw [get] at e
  refine ⟨f v,?_,?_⟩
  · rw [e]
    split
    · assumption
    · exact k
  · intro j l
    have r := a j
    rwa [get,ite_eq_left l] at r
theorem total (x y : V n) : le n x y ∨ le n y x := by
  obtain ⟨a,h,e⟩ := least n (testOr n (testPt n x) (testPt n y)) ⟨x,Or.inl rfl⟩
  rcases h with rfl | rfl
  · exact .inl (e _ (.inr rfl))
  · exact .inr (e _ (.inl rfl))
theorem transitive {x y z : V n} (p : le n x y) (q : le n y z) : le n x z := by
  obtain ⟨a,h,e⟩ := least n (testOr n (testPt n x) (testOr n (testPt n y) (testPt n z))) ⟨x,Or.inl rfl⟩
  have dx := e x (.inl rfl)
  have dy := e y (.inr (.inl rfl))
  have dz := e z (.inr (.inr rfl))
  rcases h with rfl | rfl | rfl
  · exact dz
  · rwa [antisym n p dx]
  · rwa [antisym n dy q]
theorem bounded {f b} (p : rep n b) (h : ∀ x, le n (f x) (b x))
    (P) (t : test n P) (r : ∀ x y, P (code n x y) ↔ f x = y) :
    rep n f := by
  have l := composition n (leftRep n) (leftRep n)
  have g := branch n t (represented n 1) (composition n p l)
  obtain ⟨q,hq,least⟩ := minimize n g
  have atPair (x y : V n) :
      (if P (code n x y) then ev n 1 (code n x y) else b (left n (left n (code n x y)))) =
      (if f x = y then y else b x) := by
    have get1 : left n (left n (code n x y)) = x := (model n).fst x y
    have get2 : ev n 1 (code n x y) = y := (model n).snd x y
    simp only [r,get1,get2]
  have same : q = f := by
    funext x
    obtain ⟨⟨y,e⟩,g0⟩ := least x
    have u := g0 (f x)
    rw [atPair] at e
    rw [atPair,ite_eq_left rfl] at u
    by_cases j : f x = y
    · rw [ite_eq_left j] at e; exact e.trans j.symm
    · rw [ite_eq_right j] at e
      rw [e] at u ⊢
      exact antisym n u (h x)
  exact same ▸ hq
theorem eventual (v : V n) (hv : (model n).S v) :
    (model n).Large (fun s => le n v s ∧ v ≠ s) := by
  obtain ⟨x,rfl⟩ := hv
  apply (model n).lift ((model n).frequent x)
  intro s hs h
  rw [← show (model n).r s x = (model n).H x from h]
  exact below n s hs x

theorem no_escape {I : Type} (val : I → V n) (inj : ∀ i j, val i = val j → i = j)
    (f : V n → V n)
    (graph) (t : test n graph) (r : ∀ x y, graph (code n x y) ↔ f x = y)
    (pick : V n → I)
    (correct : (model n).Large (fun s => R n s (f s) = val (pick s)))
    (escapes : ∀ i, (model n).Large (fun s => pick s ≠ i)) : False :=
  (model n).no_escape val inj f (storage n f (selection n graph t r)) pick correct escapes
end
#print axioms least
#print axioms total
#print axioms transitive
#print axioms bounded
#print axioms eventual
#print axioms no_escape
end PointModel
