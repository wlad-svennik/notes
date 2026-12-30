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
def Child (d x y : P) := Fld d y ∧ Rel (r d) x y
def Minimal (X : P → Prop) (R : P → P → Prop) (U : P → Prop) :=
  (∃ x, X x ∧ U x) → ∃ x, X x ∧ U x ∧ ∀ y, X y → R x y → ¬ U y
def WF (d : P) := ∀ c, Minimal (Fld d) (Child d) (Sat c)
def Good (g : P) := WF (l g) ∧ Fld (l g) (r g)
def Kid (g a : P) := ∃ y, Child (l g) (r g) y ∧ a=pair (l g) y

macro "point_test" : tactic => `(tactic|
  with_reducible
    repeat' first | exact input | exact const _ | assumption | apply ml | apply mr | apply join | apply read | apply trel | apply tsat | apply tb | apply teq | apply tne | apply tand | apply tor | apply tiff | apply tnot | apply timp | apply tall | apply tex)

omit [Slices P] in
theorem tfld {f g : P → P} (a : Map f) (b : Map g) :
    Test (fun x => Fld (f x) (g x)) := tsat (ml a) b
omit [Slices P] in
theorem tchild {f g h : P → P} (a : Map f) (b : Map g) (c : Map h) :
    Test (fun x => Child (f x) (g x) (h x)) := tand (tfld a c) (trel (mr a) b c)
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
omit [Slices P] in
theorem smallKid (g : P) : Small (Kid g) := by
  apply (image (smallFld (l g)) (join (const (l g)) input)).mono
  rintro a ⟨y,h,e⟩
  exact ⟨y,h.1,e⟩

theorem WF.min {d : P} (h : WF d) {U} (u : Test U) : Minimal (Fld d) (Child d) U := by
  obtain ⟨s,e⟩ := encode (a:=l (l d)) (Y:=fun t => Fld d t ∧ U t)
    (fun _ h => h.1.1) (tand (tfld (const _) input) u)
  rintro ⟨a,b,c⟩
  obtain ⟨x,g,i,j⟩ := h s ⟨a,b,(e a).mpr ⟨b,c⟩⟩
  exact ⟨x,g,((e x).mp i).2,fun y f v k => j y f v ((e y).mpr ⟨f,k⟩)⟩

/-- Reindex any small graph in a specified chart, preserving its root
    and every edge. Retain the bound for simultaneous Power Set. -/
theorem place {X : P → Prop} {R : P → P → Prop} {a : P} {i f : P → P}
    (mi : Map i) (mf : Map f) (h : ∀ x, X x → B a (i x) ∧ f (i x)=x)
    (m : Test X) (t : Test (fun z => R (l z) (r z))) (w : ∀ U, Test U → Minimal X R U) :
    ∃ d, WF d ∧ (∀ x, X x → Fld d (i x)) ∧ (∀ u, Fld d u → B a u) ∧
      ∀ x v, X x → (Child d (i x) v ↔ ∃ y, X y ∧ R x y ∧ v=i y) := by
  let Y (u : P) := B a u ∧ X (f u) ∧ u=i (f u)
  obtain ⟨c,hc⟩ := encode (a:=a) (Y:=Y) (fun _ h => h.1)
    (tand (tb (const _) input) (tand (via m mf) (teq input (comp mi mf))))
  obtain ⟨b,hb⟩ := relations a a (R:=fun u v => R (f u) (f v))
    (rel (R:=R) t (comp mf projL) (comp mf projR))
  let d := pair c b
  have field (u) : Fld d u ↔ Y u := by rw [Fld,show l d = c from left _ _,hc]
  have inc (x) (hx : X x) : Fld d (i x) := (field _).mpr
    ⟨(h x hx).1,by rw [(h x hx).2];exact ⟨hx,rfl⟩⟩
  have edge (x v) (hx : X x) : Child d (i x) v ↔ ∃ y, X y ∧ R x y ∧ v=i y := by
    rw [Child,field,show r d = b from right _ _,hb,(h x hx).2]
    constructor
    · rintro ⟨⟨_,j,e⟩,_,_,g⟩;exact ⟨_,j,g,e⟩
    · rintro ⟨y,j,g,rfl⟩
      exact ⟨(field _).mp (inc y j),(h x hx).1,(h y j).1,by rw [(h y j).2];exact g⟩
  refine ⟨d,?_,inc,fun _ e => ((field _).mp e).1,edge⟩
  rintro s ⟨u,p,q⟩
  obtain ⟨_,hx,e⟩ := (field _).mp p
  obtain ⟨x,j,k,n⟩ := w _ (tsat (const s) mi) ⟨f u,hx,by rw [← e];exact q⟩
  refine ⟨_,inc x j,k,?_⟩
  intro v _ c
  obtain ⟨y,j',w,rfl⟩ := (edge _ _ j).mp c
  exact n _ j' w

theorem graph {X : P → Prop} {R : P → P → Prop} (s : Small X) (m : Test X)
    (t : Test (fun z => R (l z) (r z))) (w : ∀ U, Test U → Minimal X R U) :
    ∃ d i, Map i ∧ WF d ∧ (∀ x, X x → Fld d (i x)) ∧
      ∀ x v, X x → (Child d (i x) v ↔ ∃ y, X y ∧ R x y ∧ v=i y) := by
  obtain ⟨a,i,f,mi,mf,h⟩ := chart s
  obtain ⟨d,e,j,_,u⟩ := place (R:=R) mi mf h m t w
  exact ⟨d,i,mi,e,j,u⟩
end
end Internal
