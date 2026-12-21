import Codes
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]
variable [Slices P]
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def Fld (d x : P) := Sat (l d) x
def Child (d x y : P) := Fld d y ∧ Sat (r d) (pair x y)
def Minimal (X : P → Prop) (R : P → P → Prop) (U : P → Prop) :=
  (∃ x, X x ∧ U x) → ∃ x, X x ∧ U x ∧ ∀ y, X y → R x y → ¬ U y
def WF (d : P) := ∀ c, Minimal (Fld d) (Child d) (Sat c)
def Good (g : P) := WF (l g) ∧ Fld (l g) (r g)
def Kid (g a : P) := ∃ y, Child (l g) (r g) y ∧ a=pair (l g) y

macro "point_test" : tactic => `(tactic|
  with_reducible
    repeat' first | exact input | exact const _ | assumption | apply ml | apply mr | apply join | apply read | apply tsat | apply tb | apply teq | apply tne | apply tand | apply tor | apply tiff | apply tnot | apply timp | apply tall | apply tex)

omit [Slices P] in
theorem tfld {f g : P → P} (a : Map f) (b : Map g) :
    Test (fun x => Fld (f x) (g x)) := tsat (ml a) b
omit [Slices P] in
theorem tchild {f g h : P → P} (a : Map f) (b : Map g) (c : Map h) :
    Test (fun x => Child (f x) (g x) (h x)) := tand (tfld a c) (tsat (mr a) (join b c))
omit [Slices P] in
theorem twf : Test (fun d : P => WF d) := by
  unfold WF Minimal Child Fld
  point_test
omit [Slices P] in
theorem tgood {f : P → P} (a : Map f) : Test (fun x => Good (f x)) :=
  tand (via twf (ml a)) (tfld (ml a) (mr a))
omit [Slices P] in
theorem tkid {f g : P → P} (a : Map f) (b : Map g) : Test (fun x => Kid (f x) (g x)) := by
  apply tex
  exact tand (tchild (ml (comp a projL)) (mr (comp a projL)) projR)
    (teq (comp b projL) (join (ml (comp a projL)) projR))
omit [Slices P] in
theorem good_pair {d x : P} : Good (pair d x) ↔ WF d ∧ Fld d x := by
  simp only [Good,left,right]
omit [Slices P] in
theorem kid_pair {d x a : P} : Kid (pair d x) a ↔ ∃ y, Child d x y ∧ a=pair d y := by
  simp only [Kid,left,right]
omit [Slices P] in
theorem Good.kid {g a : P} (h : Good g) (v : Kid g a) : Good a := by
  obtain ⟨y,c,rfl⟩ := v
  exact good_pair.mpr ⟨h.1,c.1⟩
omit [Slices P] in
theorem smallFld (d : P) : Small (Fld d) := sat_small _
theorem smallKid (g : P) : Small (Kid g) := by
  apply (image (smallFld (l g)) (join (const (l g)) input)).mono
  rintro a ⟨y,h,e⟩
  exact ⟨y,h.1,e⟩

theorem WF.min {d : P} (h : WF d) {U} (u : Test U) : Minimal (Fld d) (Child d) U := by
  obtain ⟨s,e⟩ := encode ((smallFld d).mono (Y:=fun x => Fld d x ∧ U x)
    (fun _ h => h.1)) (tand (tfld (const _) input) u)
  rintro ⟨a,b,c⟩
  obtain ⟨x,g,i,j⟩ := h s ⟨a,b,(e a).mpr ⟨b,c⟩⟩
  exact ⟨x,g,((e x).mp i).2,fun y f v k => j y f v ((e y).mpr ⟨f,k⟩)⟩

theorem graph {X : P → Prop} {R : P → P → Prop} (s : Small X) (m : Test X)
    (t : Test (fun z => R (l z) (r z))) (w : ∀ U, Test U → Minimal X R U) :
    ∃ d, WF d ∧ (∀ x, Fld d x ↔ X x) ∧
      ∀ x y, X x → (Child d x y ↔ X y ∧ R x y) := by
  obtain ⟨a,ha⟩ := encode s m
  let E (z : P) := X (l z) ∧ X (r z) ∧ R (l z) (r z) ∧ z=pair (l z) (r z)
  have sm : Small E := (product s s).mono (fun z e => ⟨_,e.1,_,e.2.1,e.2.2.2⟩)
  obtain ⟨b,hb⟩ := encode sm (tand (via m projL) (tand (via m projR)
    (tand t (teq input (join projL projR)))))
  let d := pair a b
  have f (x) : Fld d x ↔ X x := by simp only [d,Fld,left,ha]
  have c (x y) (hx : X x) : Child d x y ↔ X y ∧ R x y := by
    simp [Child,d,Fld,left,right,ha,hb,E,hx]
  refine ⟨d,?_,f,c⟩
  rintro i ⟨x,hx,h⟩
  obtain ⟨v,g,j,k⟩ := w _ (tsat (const i) input) ⟨x,(f x).mp hx,h⟩
  exact ⟨v,(f v).mpr g,j,fun y l m => k y ((f y).mp l) (((c v y g).mp m).2)⟩
end
end Internal
