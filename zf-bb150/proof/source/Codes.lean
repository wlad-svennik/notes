import Small
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]

theorem selector {X : P → Prop} (a : Test X) {A : P → P → Prop}
    (b : Test (fun z => A (l z) (r z))) (s : Small X)
    (c : ∀ x, X x → Small (A x)) : Small (fun y => ∃ x, X x ∧ A x y) := by
  let G (x u : P) := B u k ∧ ∀ y, (X x ∧ A x y) → B u y
  have m : Test (fun z => G (l z) (r z)) := by
    apply tand
    · exact tb projR (const _)
    · apply tall
      apply timp
      · apply tand
        · exact via a (ml projL)
        · apply tsame (via b (join (ml projL) projR))
          intro t;rw [left,right]
      · exact tb (mr projL) projR
  obtain ⟨g,mg,h⟩ := select (A:=G) m
  have good (x) : G x (g x) := by
    apply h
    by_cases i : X x
    · obtain ⟨u,t⟩ := c x i
      obtain ⟨v,e,f⟩ := enlarge u
      exact ⟨v,e,fun y w => f y (t y w.2)⟩
    · exact ⟨tag k,has_k _,fun _ w => (i w.1).elim⟩
  exact collect s mg (fun x => (good x).1) (fun x e y f => (good x).2 y ⟨e,f⟩)

theorem shift : ∃ d : P, ∀ x, sh d x ≠ k := by
  have : ∃ d : P, d ≠ r (k : P) := by
    by_cases e : (p : P) = r (k : P)
    · exact ⟨q,fun f => sep (P:=P) (e.trans f.symm)⟩
    · exact ⟨p,e⟩
  obtain ⟨d,h⟩ := this
  exact ⟨d,fun x e => h ((right x d).symm.trans (congrArg r e))⟩

def reads (u s x : P) := ∃ y, rd u y = x ∧ rd u (pair s y) = x
def Sat (z x : P) := B (l z) x ∧ reads (l (r (r z))) (r (r (r z))) (sh (l (r z)) x)
theorem sat_small (z : P) : Small (Sat z) := ⟨_,fun _ h => h.1⟩
theorem tsat {f g : P → P} (a : Map f) (b : Map g) :
    Test (fun x => Sat (f x) (g x)) := by
  unfold Sat reads sh
  apply tand (tb (ml a) b)
  apply tex
  have w := comp a projL
  have u := ml (mr (mr w))
  have i := join (comp b projL) (ml (mr w))
  exact tand (teq (read u projR) i) (teq (read u (join (mr (mr (mr w))) projR)) i)

theorem storage {X : P → Prop} (sx : Small X) :
    ∃ e, ∀ Y : P → Prop, Test Y → (∀ x, Y x → X x) → ∃ c, B e c ∧ ∀ x, Sat c x ↔ Y x := by
  obtain ⟨a,ha⟩ := sx
  obtain ⟨u,nz⟩ := shift (P:=P)
  obtain ⟨w,hw⟩ := image (bound a) (join input (const u))
  obtain ⟨b,kb,hb⟩ := enlarge w
  let f (x : P) := if x=k then b else tag x
  have mf : Map f := mif (teq input (const k)) (const b) (mtag input)
  obtain ⟨d,e,h⟩ := store mf
  have hd : Hull f d := by
    rintro _ ⟨t,rfl⟩ _ ⟨y,rfl⟩
    obtain ⟨z,v⟩ := h (const y)
    exact ⟨_,v t⟩
  have kd : B d k := by
    apply hd _ ⟨k,rfl⟩
    unfold f;split;exact kb;exact has_k _
  have sw (x) (hx : B a x) : B d (sh u x) :=
    hd k kd _ (by simp only [f,ite_true]; exact hb _ (hw _ ⟨x,hx,rfl⟩))
  let pack := fun t : P => pair a (pair u (pair d t))
  obtain ⟨g,hg⟩ := image (bound e) (join (const a) (join (const u) (join (const d) input)))
  refine ⟨g,?_⟩
  intro Y m sub
  let pick (t : P) : P := if Y (l t) then p else q
  have mp : Map pick := mif (via m projL) (const _) (const _)
  obtain ⟨z,hz⟩ := h mp
  refine ⟨pack (rd e z),hg _ ⟨_,⟨z,rfl⟩,rfl⟩,?_⟩
  intro x
  simp only [Sat,pack,left,right]
  have hx (t) (i : rd d t = sh u x) :
      rd d (pair (rd e z) t) = if Y x then sh u x else k := by
    rw [hz,i]
    have aeq : f (sh u x) = tag (sh u x) := ite_eq_right (nz x)
    have peq : pick (sh u x) = if Y x then p else q := by simp [pick,sh,left]
    rw [aeq,peq]
    split
    · exact diag _ _
    · exact kill _
  constructor
  · rintro ⟨_,t,e₁,e₂⟩
    by_cases v : Y x
    · exact v
    · rw [hx t e₁,ite_eq_right v] at e₂
      exact (nz x e₂.symm).elim
  · intro m
    have u := ha _ (sub _ m)
    obtain ⟨t,i⟩ := sw x u
    exact ⟨u,t,i,(hx t i).trans (ite_eq_left m)⟩

theorem encode {X : P → Prop} (s : Small X) (m : Test X) :
    ∃ c, ∀ x, Sat c x ↔ X x := by
  obtain ⟨_,f⟩ := storage s
  obtain ⟨z,_,e⟩ := f X m (fun _ t => t)
  exact ⟨z,e⟩

theorem tfalse : Test (fun _ : P => False) := const _
theorem ttrue : Test (fun _ : P => True) := const _
#print axioms storage
#print axioms selector
end
end Internal
