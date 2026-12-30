import Storage
import Iteration

namespace Internal.Ranges
open World Classical
noncomputable section
variable {P : Type} [World P]
set_option maxHeartbeats 3000000

def key : P := (other (l (p : P))).choose
def J (x : P) := pair key x
theorem undo (x : P) : r (J x) = x := right _ _
theorem avoid (x : P) : p ≠ J x := by
  intro e
  exact (other (l (p : P))).choose_spec ((left key x).symm.trans (congrArg l e.symm))

def InRange (d x : P) := ∃ y, rd d y = x
def elem (z y : P) := ∃ t, InRange (l z) t ∧ rd (r z) t = J y
def coded (X : P → Prop) := ∃ z, X = elem z

theorem rangeTest {a b : P → P} (m : Map a) (n : Map b) :
    Test (fun t => InRange (a t) (b t)) :=
  tex (A:=fun x y => rd (a x) y = b x) (teq (read (comp m projL) projR) (comp n projL))
theorem elemTest {a b : P → P} (m : Map a) (n : Map b) :
    Test (fun t => elem (a t) (b t)) := by
  unfold elem J
  apply tex
  exact tand (rangeTest (ml (comp m projL)) projR)
    (teq (read (mr (comp m projL)) projR) (join (const _) (comp n projL)))

theorem tested {X : P → Prop} (h : coded X) : Test X := by
  obtain ⟨z,rfl⟩ := h
  exact elemTest (const z) input

variable [Labels P]
theorem reader (d : P) {f} (m : Map f) :
    ∃ e, rd e d = p ∧ ∀ t, InRange d t → rd e t = f t := by
  obtain ⟨e,i,h⟩ := Labels.reader d m
  exact ⟨e,i,by rintro _ ⟨x,rfl⟩;exact h x⟩

theorem empty : coded (fun _ : P => False) := by
  obtain ⟨e,_,h⟩ := reader (p : P) (const p)
  refine ⟨pair p e,funext fun x => propext ⟨False.elim,?_⟩⟩
  simp only [elem,left,right]
  rintro ⟨t,i,j⟩
  exact avoid x ((h t i).symm.trans j)

theorem separate {X A : P → Prop} (c : coded X) (m : Test A) :
    coded (fun x => X x ∧ A x) := by
  obtain ⟨z,rfl⟩ := c
  let f (x : P) := rd (r z) x
  have mf : Map f := read (const _) input
  obtain ⟨e,_,h⟩ := reader (l z) (mif (via m (mr mf)) mf (const p))
  refine ⟨pair (l z) e,funext fun x => propext ?_⟩
  simp only [elem,left,right]
  constructor
  · rintro ⟨⟨t,i,j⟩,a⟩
    refine ⟨t,i,?_⟩
    rw [h t i]
    simp only [f,j,undo,ite_eq_left a]
  · rintro ⟨t,i,j⟩
    rw [h t i] at j
    split at j
    · rename_i v
      rw [j,undo] at v
      exact ⟨⟨_,i,j⟩,v⟩
    · exact (avoid x j).elim

theorem adjoin (X : P → Prop) (y : P) (c : coded X) :
    coded (fun x => X x ∨ x=y) := by
  obtain ⟨z,rfl⟩ := c
  have mj : Map (J (P:=P)) := join (const _) input
  obtain ⟨d,zero,grow⟩ := reader (l z) mj
  obtain ⟨e,_,h⟩ := reader d (mif (teq input (const p)) (const (J y))
    (mif (rangeTest (const (l z)) projR) (read (const (r z)) projR) (const p)))
  refine ⟨pair d e,funext fun x => propext ?_⟩
  simp only [elem,left,right]
  constructor
  · rintro (⟨t,i,j⟩|rfl)
    · have a : InRange d (J t) := ⟨_,grow t i⟩
      refine ⟨_,a,?_⟩
      rw [h _ a]
      simp only [ite_eq_right (Ne.symm (avoid t)),undo,ite_eq_left i,j]
    · have a : InRange d p := ⟨_,zero⟩
      exact ⟨_,a,by rw [h _ a];simp⟩
  · rintro ⟨t,i,j⟩
    rw [h _ i] at j
    split at j
    · exact .inr ((inj j).2.symm)
    · split at j
      · rename_i a
        exact .inl ⟨_,a,j⟩
      · exact (avoid x j).elim

theorem single (x : P) : coded (fun y => y=x) := by
  simpa only [false_or] using adjoin _ x empty

/- Quantification over coded subclasses is just point quantification. -/
omit [Labels P] in
theorem formula (g : P → P) (a b : P) :
    LocalReach.reaches coded g a b ↔
    ∃ d, elem d a ∧ elem d b ∧ ∀ e, (∀ x, elem e x → elem d x) →
      elem e a → (∀ x, elem e x → elem d (g x) → elem e (g x)) → elem e b := by
  constructor
  · rintro ⟨_,⟨d,rfl⟩,u,v,h⟩
    exact ⟨d,u,v,fun e => h _ ⟨e,rfl⟩⟩
  · rintro ⟨d,u,v,h⟩
    exact ⟨_,⟨d,rfl⟩,u,v,by rintro _ ⟨e,rfl⟩;exact h e⟩

omit [Labels P] in
theorem uniform {g : P → P → P} {a b} (m : Map (fun z => g (l z) (r z)))
    (u : Map a) (v : Map b) : Test (fun x => LocalReach.reaches coded (g x) (a x) (b x)) := by
  apply tsame _ (fun x => (formula (g x) (a x) (b x)).symm)
  apply tex
  apply tand (elemTest projR (comp u projL))
  apply tand (elemTest projR (comp v projL))
  apply tall
  apply timp (tall (A:=fun z x => elem (r z) x → elem (r (l z)) x)
    (timp (elemTest (mr projL) projR) (elemTest (mr (ml projL)) projR)))
  apply timp (elemTest projR (comp u (ml projL)))
  refine timp ?_ (elemTest projR (comp v (ml projL)))
  apply tall
  have step := binaryMap (g:=g) m (ml (ml projL)) projR
  exact timp (elemTest (mr projL) projR)
    (timp (elemTest (mr (ml projL)) step) (elemTest (mr projL) step))

@[instance_reducible] def iteration (P : Type) [World P] [Labels P] : Iteration P where
  reach := LocalReach.reaches coded
  start := fun {g} _ a => LocalReach.start coded g a (single a)
  step := fun {g} _ => LocalReach.step coded g
    (fun _ _ i j => separate i (tested j)) adjoin
  least := fun {g} _ {A} t a i h x =>
    LocalReach.inductionOn coded g A (fun _ c => separate c t) a x i h
  uniform := fun m u v => uniform m u v
end
end Internal.Ranges
#print axioms Internal.Ranges.iteration
