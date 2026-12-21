import SetValues
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]
variable [Slices P]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

open ZF150

def interpret (ρ : Nat → P) : Formula → Prop
  | .bot => False
  | .eq i j => EqG (ρ i) (ρ j)
  | .mem i j => Bel (ρ i) (ρ j)
  | .imp p q => interpret ρ p → interpret ρ q
  | .all p => ∀ x, Good x → interpret (push x ρ) p

theorem translate (φ) (ρ : Nat → P) (σ : Nat → V P) (h : ∀ i, EqG (ρ i) (rep (σ i))) :
    interpret ρ φ ↔ holds mem σ φ := by
  induction φ generalizing ρ σ with
  | bot => rfl
  | eq i j =>
    rw [interpret,holds]
    constructor
    · intro e
      have u := (h i).symm.trans (e.trans (h j))
      simpa only [rep_id] using (obj_eq (ha:=valid (σ i)) (hb:=valid (σ j))).mpr u
    · intro e;exact (h i).trans (by rw [e];exact (h j).symm)
  | mem i j =>
    exact ⟨fun e => Bel.resp e (h i) (h j),
      fun e => Bel.resp e (h i).symm (h j).symm⟩
  | imp p q a b => rw [interpret,holds,a ρ σ h,b ρ σ h]
  | all p ih =>
    rw [interpret,holds]
    constructor
    · intro e x
      apply (ih (push (rep x) ρ) _ _).mp (e _ (valid x))
      intro i;cases i; exact EqG.refl _;exact h _
    · intro e x hx
      apply (ih _ (push (obj x hx) σ) _).mpr (e _)
      intro i;cases i;exact (rep_obj _ _).symm;exact h _

omit [Slices P] in
theorem testInterpret (φ) (ρ : P → Nat → P) (m : ∀ i, Map (fun x => ρ x i)) :
    Test (fun x => interpret (ρ x) φ) := by
  induction φ generalizing ρ with
  | bot => exact tfalse
  | eq i j => exact tEqG (m _) (m _)
  | mem i j => exact tBel (m _) (m _)
  | imp p q a b => exact timp (a _ m) (b _ m)
  | all p ih =>
    simp only [interpret]
    apply tall
    apply timp (tgood projR)
    apply ih (fun z => push (r z) (ρ (l z)))
    intro i; cases i; exact projR;exact comp (m _) projL

theorem separation (a : V P) (φ) (ρ : Nat → V P) :
    ∃ w, ∀ x, mem x w ↔ mem x a ∧ holds mem (push x ρ) φ := by
  let F (u : P) := interpret (push u (rep ∘ ρ)) φ
  have t : Test F := testInterpret φ (fun u => push u (rep ∘ ρ))
    (by intro i;cases i;exact input;exact const _)
  have e (u) (h : Good u) : F u ↔ holds mem (push (obj u h) ρ) φ :=
    translate _ _ _ (by intro i;cases i;exact (rep_obj _ _).symm;exact EqG.refl _)
  obtain ⟨w,f⟩ := assemble (X:=fun u => Kid (rep a) u ∧ F u)
    ((smallKid (rep a)).mono (fun _ i => i.1)) (tand (tkid (const _) input) t)
    (fun _ i => (valid a).kid i.1)
  refine ⟨w,fun x => (f x).trans ?_⟩
  constructor
  · rintro ⟨u,⟨k,m⟩,rfl⟩
    exact ⟨obj_mem.mpr k.bel,(e _ _).mp m⟩
  · rintro ⟨i,j⟩
    obtain ⟨u,k,rfl⟩ := child.mp i
    exact ⟨u,⟨k,(e _ _).mpr j⟩,rfl⟩

theorem rangeV {X : P → Prop} (s : Small X) (t : Test X)
    {F : P → P} (m : Map F) (g : ∀ i, X i → Good (F i)) :
    ∃ w : V P, ∀ y, mem y w ↔ ∃ i, ∃ h : X i, y=obj (F i) (g i h) := by
  have u : Test (fun z => ∃ i, X i ∧ z=F i) := by
    apply tex
    exact tand (via t projR) (teq projL (comp m projR))
  obtain ⟨w,e⟩ := assemble (image s m) u (by rintro _ ⟨i,h,rfl⟩;exact g i h)
  refine ⟨w,fun y => (e y).trans ?_⟩
  constructor
  · rintro ⟨_,⟨i,h,rfl⟩,rfl⟩; exact ⟨_,h,rfl⟩
  · rintro ⟨i,h,rfl⟩;exact ⟨_,⟨_,h,rfl⟩,rfl⟩

theorem replacement (a : V P) (φ) (ρ : Nat → V P)
    (func : ∀ x, mem x a → ∀ y z, (holds mem (push y (push x ρ)) φ ∧
      holds mem (push z (push x ρ)) φ) → y=z) :
    ∃ w, ∀ y, mem y w ↔ ∃ x, mem x a ∧ holds mem (push y (push x ρ)) φ := by
  let R (x y : P) := Good y ∧ interpret (push y (push x (rep ∘ ρ))) φ
  have m : Test (fun z => R (l z) (r z)) := by
    apply tand (tgood projR)
    apply testInterpret φ (fun z => push (r z) (push (l z) (rep ∘ ρ)))
    intro i;cases i;exact projR
    next i => cases i;exact projL;exact const _
  have e (u v) (hu : Good u) (hv : Good v) :
      R u v ↔ holds mem (push (obj v hv) (push (obj u hu) ρ)) φ := by
    apply (and_iff_right hv).trans
    apply translate
    intro i;cases i;exact (rep_obj _ _).symm
    next i => cases i;exact (rep_obj _ _).symm;exact EqG.refl _
  obtain ⟨f,mf,h⟩ := select (A:=R) m
  let X (u : P) := Kid (rep a) u ∧ ∃ v, R u v
  have gx (u) (hx : X u) := (h u hx.2).1
  have tx : Test X := tand (tkid (const _) input) (tex (A:=R) m)
  obtain ⟨w,d⟩ := rangeV ((smallKid (rep a)).mono (fun _ (v : X _) => v.1)) tx mf gx
  have ok (u) (i : X u) := (e u _ ((valid a).kid i.1) (gx u i)).mp (h u i.2)
  refine ⟨w,fun y => (d y).trans ?_⟩
  constructor
  · rintro ⟨u,i,rfl⟩;exact ⟨_,obj_mem.mpr i.1.bel,ok u i⟩
  · rintro ⟨x,mx,fy⟩
    obtain ⟨u,k,rfl⟩ := child.mp mx
    have i : X u := ⟨k,rep y,(e u _ ((valid a).kid k) (valid y)).mpr (by rw [rep_id];exact fy)⟩
    exact ⟨u,i,func _ mx _ _ ⟨fy,ok u i⟩⟩

end
end Internal
