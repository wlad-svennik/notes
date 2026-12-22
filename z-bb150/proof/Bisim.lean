import Fields
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]
variable [Slices P]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def Matches (R : P → P → Prop) (x y : P) :=
  (∀ u, Kid x u → ∃ v, Kid y v ∧ R u v) ∧ (∀ v, Kid y v → ∃ u, Kid x u ∧ R u v)
def Links (d e s x y : P) := ∃ u v, Fld d u ∧ Fld e v ∧
    x=pair d u ∧ y=pair e v ∧ Rel s u v
def EqG (a b : P) := ∃ s, Matches (Links (l a) (l b) s) a b ∧
  ∀ x y, Links (l a) (l b) s x y → Matches (Links (l a) (l b) s) x y
def Bel (a b : P) := ∃ u, Kid b u ∧ EqG a u

macro "graph_test" : tactic => `(tactic|
  with_reducible
    repeat' first | exact input | exact const _ | assumption | apply ml | apply mr | apply join | apply read | apply tkid | apply tgood | apply tchild | apply tfld | apply trel | apply tsat | apply tb | apply teq | apply tne | apply tand | apply tor | apply tiff | apply tnot | apply timp | apply tall | apply tex)

omit [Slices P] in
theorem teqg : Test (fun z : P => EqG (l z) (r z)) := by
  unfold EqG Matches Links
  graph_test

omit [Slices P] in
theorem tEqG {f g : P → P} (a : Map f) (b : Map g) : Test (fun x => EqG (f x) (g x)) :=
  rel (R:=EqG) teqg a b
omit [Slices P] in
theorem tBel {f g : P → P} (a : Map f) (b : Map g) : Test (fun x => Bel (f x) (g x)) := by
  apply tex
  exact tand (tkid (comp b projL) projR) (tEqG (comp a projL) projR)
omit [Slices P] in
theorem Matches.mono {R S : P → P → Prop} {x y} (h : Matches R x y)
    (f : ∀ u v, Kid x u → Kid y v → R u v → S u v) : Matches S x y := by
  constructor
  · intro u i
    obtain ⟨v,j,e⟩ := h.1 _ i
    exact ⟨v,j,f _ _ i j e⟩
  · intro v j
    obtain ⟨u,i,e⟩ := h.2 _ j
    exact ⟨u,i,f _ _ i j e⟩

theorem coind {R : P → P → Prop} (m : Test (fun z => R (l z) (r z)))
    (h : ∀ x y, R x y → Matches R x y) {a b} (w : R a b) : EqG a b := by
  let d := l a
  let e := l b
  obtain ⟨s,c⟩ := relations (l (l d)) (l (l e))
    (R:=fun u v => R (pair d u) (pair e v))
    (rel (R:=R) m (join (const _) projL) (join (const _) projR))
  have cl (x y) (i : l x = d) (j : l y = e) (z : R x y) : Matches (Links d e s) x y := by
    apply (h _ _ z).mono
    rintro _ _ ⟨u,hx,rfl⟩ ⟨v,hy,rfl⟩ g
    rw [i] at hx
    rw [j] at hy
    rw [i,j] at g ⊢
    exact ⟨_,_,hx.1,hy.1,rfl,rfl,(c _ _).mpr ⟨hx.1.1,hy.1.1,g⟩⟩
  refine ⟨s,cl _ _ rfl rfl w,?_⟩
  rintro _ _ ⟨u,v,_,_,rfl,rfl,b⟩
  exact cl _ _ (left _ _) (left _ _) ((c _ _).mp b).2.2

omit [Slices P] in
theorem EqG.step {x y : P} (h : EqG x y) : Matches EqG x y := by
  obtain ⟨s,e,c⟩ := h
  apply e.mono
  intro u v _ _ z
  have copy := z
  obtain ⟨i,j,_,_,rfl,rfl,_⟩ := copy
  refine ⟨s,?_,?_⟩
  · rw [left,left];exact c _ _ z
  · rw [left,left];exact c
theorem EqG.refl (a : P) : EqG a a := by
  apply coind (R:=Eq) (teq projL projR) _ rfl
  rintro x _ rfl
  exact ⟨fun u i => ⟨u,i,rfl⟩,fun v j => ⟨v,j,rfl⟩⟩
theorem EqG.symm {a b : P} (e : EqG a b) : EqG b a := by
  apply coind (R:=fun x y => EqG y x) (tEqG projR projL) _ e
  exact fun x y h => ⟨h.step.2,h.step.1⟩
theorem EqG.trans {a b c : P} (e : EqG a b) (f : EqG b c) : EqG a c := by
  apply coind (R:=fun x y => ∃ z, EqG x z ∧ EqG z y) _ _ ⟨b,e,f⟩
  · apply tex
    exact tand (tEqG (ml projL) projR) (tEqG projR (mr projL))
  · rintro x y ⟨z,i,j⟩
    constructor
    · intro u k
      obtain ⟨t,h,g⟩ := i.step.1 _ k
      obtain ⟨v,l,r⟩ := j.step.1 _ h
      exact ⟨v,l,t,g,r⟩
    · intro v k
      obtain ⟨t,h,g⟩ := j.step.2 _ k
      obtain ⟨u,l,r⟩ := i.step.2 _ h
      exact ⟨u,l,t,r,g⟩
theorem EqG.ext {a b : P} (e : Matches EqG a b) : EqG a b := by
  apply coind (R:=fun x y => EqG x y ∨ x=a ∧ y=b)
    (tor teqg (tand (teq projL (const _)) (teq projR (const _)))) _ (.inr ⟨rfl,rfl⟩)
  rintro x y (h|⟨rfl,rfl⟩)
  · exact h.step.mono fun _ _ _ _ r => .inl r
  · exact e.mono fun _ _ _ _ r => .inl r
theorem Bel.resp {x y a b : P} (h : Bel x a) (e : EqG x y) (f : EqG a b) : Bel y b := by
  obtain ⟨u,k,i⟩ := h
  obtain ⟨v,j,r⟩ := f.step.1 _ k
  exact ⟨v,j,e.symm.trans (i.trans r)⟩
theorem Kid.bel {a b : P} (h : Kid a b) : Bel b a := ⟨_,h,EqG.refl _⟩

end
end Internal
