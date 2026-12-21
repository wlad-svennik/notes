import World
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]
def D (x y t : P) := rd (pair x t) y
def k : P := D p q p
def yes : P := if (p : P)=k then q else p
theorem distinct : (yes : P) ≠ k := by
  unfold yes
  split
  next e => exact fun g => sep (P:=P) (e.trans g.symm)
  next e => exact e

def N (x y t : P) := D (D x y p) (D x y q) t
theorem neg_gate (x y t : P) : N x y t = if x=y then D p q t else t := by
  unfold N D
  split
  next e => subst y;rw [diag,diag]
  next e => rw [diff _ _ e,diag]
theorem collapse_yes : D p q (yes : P) = k := by
  unfold yes
  split
  · exact (diff _ _ (sep (P:=P))).symm
  · rfl
theorem collapse_k : D p q (k : P) = k := idem

theorem mapD {f g j : P → P} (a : Map f) (b : Map g) (c : Map j) :
   Map (fun x => D (f x) (g x) (j x)) := read (join a c) b
theorem mapN {f g j : P → P} (a : Map f) (b : Map g) (c : Map j) :
   Map (fun x => N (f x) (g x) (j x)) :=
  mapD (mapD a b (const _)) (mapD a b (const _)) c

def bit (b : Prop) : P := if b then yes else k
def Test (A : P → Prop) := Map (fun x => bit (P:=P) (A x))
theorem msame {f g : P → P} (a : Map f) (e : ∀ x, f x = g x) : Map g :=
  (funext e) ▸ a
theorem tsame {A B : P → Prop} (a : Test A) (e : ∀ x, A x ↔ B x) : Test B :=
  (funext fun x => propext (e x)) ▸ a
theorem via {A : P → Prop} {f : P → P} (a : Test A) (b : Map f) :
    Test (fun x => A (f x)) := comp a b

theorem tne {f g : P → P} (a : Map f) (b : Map g) :
    Test (fun x => f x ≠ g x) := by
  apply msame (mapN a b (const yes))
  intro x
  rw [neg_gate,collapse_yes]
  by_cases e : f x=g x <;> simp [bit,e]
theorem tnot {A : P → Prop} (a : Test A) : Test (fun x => ¬ A x) := by
  apply tsame (tne (show Map (fun x => bit (P:=P) (A x)) from a) (const yes))
  intro x
  by_cases e : A x <;> simp [bit,e,Ne.symm (distinct (P:=P))]
theorem teq {f g : P → P} (a : Map f) (b : Map g) :
    Test (fun x => f x = g x) :=
  tsame (tnot (tne a b)) (fun _ => not_not)
theorem tand {A B : P → Prop} (a : Test A) (b : Test B) : Test (fun x => A x ∧ B x) := by
  apply msame (mapN (show Map (fun x => bit (P:=P) (A x)) from a) (const k)
    (show Map (fun x => bit (P:=P) (B x)) from b))
  intro x
  rw [neg_gate]
  by_cases e : A x <;> by_cases h : B x <;> simp [bit,e,h,distinct,collapse_yes,collapse_k]
theorem tor {A B : P → Prop} (a : Test A) (b : Test B) : Test (fun x => A x ∨ B x) :=
  tsame (tnot (tand (tnot a) (tnot b))) (fun x => by by_cases e : A x <;> simp [e])
theorem timp {A B : P → Prop} (a : Test A) (b : Test B) : Test (fun x => A x → B x) :=
  tsame (tor (tnot a) b) (fun x => by by_cases e : A x <;> simp [e])
theorem tiff {A B : P → Prop} (a : Test A) (b : Test B) : Test (fun x => A x ↔ B x) :=
  tsame (tand (timp a b) (timp b a)) (fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩)

theorem select {A : P → P → Prop} (a : Test (fun z => A (l z) (r z))) :
    ∃ f, Map f ∧ ∀ x, (∃ y, A x y) → A x (f x) := by
  let g (z : P) := pair (l z) (bit (P:=P) (A (l z) (r z)))
  have mg : Map g := join projL a
  obtain ⟨u,mu,e⟩ := inverse mg
  refine ⟨fun x => r (u (pair x yes)),comp projR (comp mu (join input (const yes))),?_⟩
  rintro x ⟨y,h⟩
  have w := e (pair x y)
  have t : g (pair x y) = pair x yes := by simp [g,left,right,bit,h]
  rw [t] at w
  have b := congrArg l w
  have c := congrArg r w
  simp only [g,left,right] at b c
  rw [b] at c
  apply Classical.byContradiction
  intro bad
  simp [bit,bad,Ne.symm (distinct (P:=P))] at c

theorem tex {A : P → P → Prop} (a : Test (fun z => A (l z) (r z))) :
    Test (fun x => ∃ y, A x y) := by
  obtain ⟨f,mf,s⟩ := select a
  apply tsame (via a (join input mf))
  intro x
  rw [left,right]
  exact ⟨fun h => ⟨_,h⟩,s x⟩
theorem tall {A : P → P → Prop} (a : Test (fun z => A (l z) (r z))) :
    Test (fun x => ∀ y, A x y) :=
  tsame (tnot (tex (A:=fun x y => ¬ A x y) (tnot a))) (fun _ => by simp)

theorem mif {A : P → Prop} (a : Test A) {f g} (b : Map f) (c : Map g) :
    Map (fun x => if A x then f x else g x) := by
  have d : Test (fun z : P => (A (l z) ∧ r z = f (l z)) ∨ (¬ A (l z) ∧ r z = g (l z))) :=
    tor (tand (via a projL) (teq projR (comp b projL)))
        (tand (tnot (via a projL)) (teq projR (comp c projL)))
  obtain ⟨u,mu,s⟩ := select (A:=fun x y => (A x ∧ y=f x) ∨ (¬ A x ∧ y=g x)) d
  apply msame mu
  intro x
  split
  next h => exact ((s x ⟨_,Or.inl ⟨h,rfl⟩⟩).resolve_right (fun j => j.1 h)).2
  next h => exact ((s x ⟨_,Or.inr ⟨h,rfl⟩⟩).resolve_left (fun j => h j.1)).2

theorem kill (t : P) : D p q t = k := by
  let f (x : P) := if x=p then t else p
  have mf : Map f := mif (teq input (const p)) (const t) (const p)
  -- A direct extra law for represented functions is used here.
  have e := World.collapse mf
  simpa [f,Ne.symm (sep (P:=P)),D,k] using e
end
end Internal
