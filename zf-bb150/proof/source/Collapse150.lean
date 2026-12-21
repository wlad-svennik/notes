import Universe150

/-! Forget the actions and dictionary annotations. The elements of a table
are the points of its small carrier. The extensional collapse is by matching
children on both sides. -/
namespace Fusion.Collapse
open Universe Universe.P
noncomputable section

def nilF : Family := ⟨Empty,Empty.elim⟩
def sons : P → Family
  | .tab _ A a _ => ⟨A,a⟩
  | _ => nilF

def compareSons (a b : Family) (r : a.I → P → Prop) : Prop :=
  (∀ i, ∃ j, r i (b.atI j)) ∧ (∀ j, ∃ i, r i (b.atI j))

def bisim : P → P → Prop
  | .tab _ A a _, y => compareSons ⟨A,a⟩ (sons y) (fun i z => bisim (a i) z)
  | _, y => compareSons nilF (sons y) (fun i _ => Empty.elim i)

theorem unfold_bisim (x y) : bisim x y ↔
    (∀ i, ∃ j, bisim ((sons x).atI i) ((sons y).atI j)) ∧
    (∀ j, ∃ i, bisim ((sons x).atI i) ((sons y).atI j)) := by
  cases x
  case tab => rfl
  all_goals
    constructor
    · intro h; exact ⟨fun i => Empty.elim i,fun j =>
        let e := h.2 j
        Empty.elim e.choose⟩
    · intro h; exact ⟨fun i => Empty.elim i,fun j => Empty.elim (h.2 j).choose⟩

theorem treeInd {p : P → Prop} (step : ∀ x, (∀ i, p ((sons x).atI i)) → p x) (x) : p x := by
  induction x with
  | tab n A a w ih _ => exact step _ ih
  | _ => exact step _ (fun i => Empty.elim i)

theorem refl (x) : bisim x x := by
  induction x using treeInd with
  | step x ih => exact (unfold_bisim _ _).mpr ⟨fun i => ⟨i,ih i⟩,fun i => ⟨i,ih i⟩⟩
theorem symm (x y) (e : bisim x y) : bisim y x := by
  induction x using treeInd generalizing y with
  | step x ih =>
    obtain ⟨a,b⟩ := (unfold_bisim _ _).mp e
    apply (unfold_bisim _ _).mpr
    exact ⟨fun j => ⟨_,ih _ _ (b j).choose_spec⟩,fun i => ⟨_,ih i _ (a i).choose_spec⟩⟩
theorem trans (x y z) (e : bisim x y) (d : bisim y z) : bisim x z := by
  induction x using treeInd generalizing y z with
  | step x ih =>
    obtain ⟨a,b⟩ := (unfold_bisim _ _).mp e
    obtain ⟨c,f⟩ := (unfold_bisim _ _).mp d
    apply (unfold_bisim _ _).mpr
    constructor
    · intro i
      obtain ⟨j,u⟩ := a i
      obtain ⟨k,v⟩ := c j
      exact ⟨k,ih i _ _ u v⟩
    · intro k
      obtain ⟨j,v⟩ := f k
      obtain ⟨i,u⟩ := b j
      exact ⟨i,ih i _ _ u v⟩

def setoid : Setoid P := ⟨bisim,refl,fun {_ _} => symm _ _,fun {_ _ _} => trans _ _ _⟩
abbrev V := Quotient setoid
def val : P → V := Quotient.mk setoid
theorem exact_iff (x y) : val x = val y ↔ bisim x y := ⟨fun e => Quotient.exact e,fun e => Quotient.sound (s:=setoid) e⟩

def mem (x y : V) : Prop := ∃ p i, val p = y ∧ x = val ((sons p).atI i)
theorem mem_val (x : V) (p) : mem x (val p) ↔ ∃ i, x = val ((sons p).atI i) := by
  constructor
  · rintro ⟨q,i,e,rfl⟩
    obtain ⟨j,h⟩ := ((unfold_bisim q p).mp ((exact_iff _ _).mp e)).1 i
    exact ⟨j,(exact_iff _ _).mpr h⟩
  · rintro ⟨i,g⟩
    exact ⟨p,i,rfl,g⟩

theorem ext (x y : V) (e : ∀ t, mem t x ↔ mem t y) : x = y := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep x
  obtain ⟨q,rfl⟩ := Quotient.exists_rep y
  apply (exact_iff _ _).mpr
  apply (unfold_bisim _ _).mpr
  constructor
  · intro i
    obtain ⟨j,h⟩ := (mem_val _ q).mp ((e _).mp ((mem_val _ p).mpr ⟨i,rfl⟩))
    exact ⟨j,(exact_iff _ _).mp h⟩
  · intro j
    obtain ⟨i,h⟩ := (mem_val _ p).mp ((e _).mpr ((mem_val _ q).mpr ⟨j,rfl⟩))
    exact ⟨i,(exact_iff _ _).mp h.symm⟩

def rep (x : V) : P := (Quotient.exists_rep x).choose
theorem rep_eq (x : V) : val (rep x) = x := (Quotient.exists_rep x).choose_spec

def sup (I : Type) (f : I → V) : V := val (tab 0 I (fun i => (rep (f i))) (fun _ _ => o))
theorem mem_sup {I} {f : I → V} (x) : mem x (sup I f) ↔ ∃ i, x = f i := by
  unfold sup
  rw [mem_val]
  change (∃ i, x = val (rep (f i))) ↔ _
  simp only [rep_eq]

def ix (x : V) : Type := (sons (rep x)).I
def elt (x : V) (i : ix x) := val ((sons (rep x)).atI i)
theorem members (t x : V) : mem t x ↔ ∃ i, t = elt x i := by
  have e := mem_val t (rep x)
  have q : val (rep x) = x := rep_eq _
  rw [q] at e
  exact e

theorem inductionV (A : V → Prop) (step : ∀ x, (∀ y, mem y x → A y) → A x) (x : V) : A x := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep x
  change A (val p)
  apply treeInd (p:=fun p => A (val p)) _ p
  intro q ih
  apply step
  intro y h
  obtain ⟨i,rfl⟩ := (mem_val _ _).mp h
  exact ih i

#print axioms ext
#print axioms mem_sup
#print axioms inductionV
end
end Fusion.Collapse
