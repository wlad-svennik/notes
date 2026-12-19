import Ground

/- Compactness for the ground instances, by choosing one propositional
   letter at a time while keeping every finite list satisfiable. -/
namespace Second
open Encoding
def Good (i : Nat) (v : Atom → Prop) :=
  ∀ l : List PropFm, (∀ p ∈ l, Rule p) →
  ∃ a, (∀ p ∈ l, p.val a) ∧ ∀ x, atom x < i → (a x ↔ v x)

theorem extendGood {i v} (h : Good i v) :
    ∃ w, Good (i+1) w ∧ ∀ x, atom x < i → (w x ↔ v x) := by
  classical
  let set (b : Prop) (x : Atom) := if atom x = i then b else v x
  suffices q : Good (i+1) (set True) ∨ Good (i+1) (set False) by
    have e (b : Prop) (x) (lt : atom x < i) : set b x ↔ v x := by simp [set,Nat.ne_of_lt lt]
    exact q.elim (fun a => ⟨_,a,e _⟩) (fun a => ⟨_,a,e _⟩)
  by_cases ht : Good (i+1) (set True)
  · exact .inl ht
  right
  unfold Good at ht
  obtain ⟨l,cl⟩ := Classical.not_forall.mp ht
  obtain ⟨hl,no⟩ := Classical.not_imp.mp cl
  intro r hr
  obtain ⟨a,ha,ea⟩ := h (l++r) (fun p d => (List.mem_append.mp d).elim (hl p) (hr p))
  refine ⟨a,fun p d => ha p (List.mem_append_right l d),?_⟩
  intro x hx
  by_cases e : atom x=i
  · simp only [set,e,ite_true,iff_false]
    intro ax
    apply no
    refine ⟨a,fun p d => ha p (List.mem_append_left _ d),?_⟩
    intro y hy
    by_cases eq : atom y=i
    · obtain rfl := (atomEq y x).mp (eq.trans e.symm)
      simp [set,eq,ax]
    · simpa [set,eq] using ea y (by omega)
  · simpa [set,e] using ea x (by omega)

def bound : PropFm → Nat
 | .at' x => atom x + 1
 | .neg p => bound p
 | .and p q => max (bound p) (bound q)
theorem agrees (p : PropFm) (v w : Atom → Prop)
    (h : ∀ x, atom x < bound p → (v x ↔ w x)) : p.val v ↔ p.val w := by
  induction p with
  | at' x => exact h x (Nat.lt_succ_self _)
  | neg p ih => exact not_congr (ih h)
  | and p q ih jh =>
    rw [bound] at h
    exact and_congr (ih (fun x a => h x (Nat.lt_of_lt_of_le a (Nat.le_max_left _ _))))
      (jh (fun x a => h x (Nat.lt_of_lt_of_le a (Nat.le_max_right _ _))))

theorem compact (n : ¬Refuted) : ∃ a, Valid a := by
  classical
  have base : Good 0 (fun _ => False) := by
    intro l hl
    obtain ⟨v,h⟩ := (Classical.byContradiction (fun no => n ⟨l,hl,no⟩) :
      ∃ a, ∀ p ∈ l, PropFm.val a p)
    exact ⟨v,h,by intro x e; omega⟩
  let Stage (i : Nat) := {v // Good i v}
  let chain : (i : Nat) → Stage i :=
    Nat.rec (motive:=Stage) ⟨_,base⟩ (fun _ v => ⟨_,(extendGood v.property).choose_spec.1⟩)
  have step (i x) (h : atom x < i) : (chain (i+1)).val x ↔ (chain i).val x :=
    (extendGood (chain i).property).choose_spec.2 x h
  let a (x) := (chain (atom x + 1)).val x
  have limit (i x) (lt : atom x < i) : (chain i).val x ↔ a x := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases e : atom x = i
      · subst i; exact Iff.rfl
      · exact (step i x (by omega)).trans (ih (by omega))
  refine ⟨a,?_⟩
  intro p r
  obtain ⟨w,h,e⟩ := (chain (bound p)).property [p] (by simp [r])
  exact (agrees p w a (fun x d => (e x d).trans (limit _ x d))).mp (h p (by simp))

#print axioms compact
end Second
