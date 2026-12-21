import Storage
import Iteration

namespace Internal.Paths
open World Classical
noncomputable section
variable {P : Type} [World P]
set_option maxHeartbeats 3000000

def twice (d y : P) := rd d (rd d y)
def field (d x : P) := ∃ y, twice d y = x
def Stable (g : P → P) (X : P → Prop) := ∀ x, X x → X (g x)
def closeAt (g : P → P) (a t x : P) := if x=t then a else g x
def Minimal (g : P → P) (X : P → Prop) :=
  ∀ d, (∀ x, field d x → X x) → Stable g (field d) → ∀ x, X x → field d x
def Path (g : P → P) (a : P) (A : P → Prop) (z : P) :=
  let X := field (l z)
  let t := r z
  X a ∧ X t ∧ (∀ x, X x → A x) ∧ Stable (closeAt g a t) X ∧ Minimal (closeAt g a t) X
def family (e x : P) := ∃ z, field e z ∧ field (l z) x
def reach (g : P → P) (a x : P) := ∀ e, family e a → Stable g (family e) → family e x

theorem tf {u v : P → P} (m : Map u) (n : Map v) : Test (fun x => field (u x) (v x)) := by
  unfold field twice
  apply tex
  exact teq (read (comp m projL) (read (comp m projL) projR)) (comp n projL)

theorem familyTest {u v : P → P} (m : Map u) (n : Map v) :
    Test (fun x => family (u x) (v x)) := by
  unfold family
  apply tex
  exact tand (tf (comp m projL) projR) (tf (ml projR) (comp n projL))

theorem uniform {g : P → P → P} {a b} (m : Map (fun z => g (l z) (r z)))
    (u : Map a) (v : Map b) : Test (fun x => reach (g x) (a x) (b x)) := by
  unfold reach Stable
  apply tall
  apply timp (familyTest projR (comp u projL))
  refine timp ?_ (familyTest projR (comp v projL))
  apply tall
  exact timp (familyTest (mr projL) projR)
    (familyTest (mr projL) (binaryMap (g:=g) m (ml projL) projR))

theorem pathTest {g : P → P} {A} (m : Map g) (a : P) (h : Test A) :
    Test (Path g a A) := by
  unfold Path Minimal Stable closeAt
  apply tand (tf projL (const a))
  apply tand (tf projL projR)
  apply tand (tall (A:=fun z x => field (l z) x → A x)
    (timp (tf (ml projL) projR) (via h projR)))
  apply tand
  · apply tall
    exact timp (tf (ml projL) projR)
      (tf (ml projL) (mif (teq projR (mr projL)) (const a) (comp m projR)))
  · apply tall
    have x := tf (mr projL) (projR (P:=P))
    have y := tf (ml (ml projL)) (projR (P:=P))
    apply timp
    · apply tall;exact timp x y
    apply timp
    · apply tall
      exact timp x (tf (mr projL) (mif (teq projR (mr (ml projL))) (const a) (comp m projR)))
    · apply tall;exact timp y x

variable [Twice P]

theorem within {g : P → P} {A : P → Prop} (m : Map g) (t : Test A)
    (nonempty : ∃ x, A x) (stable : Stable g A) :
    ∃ d, (∀ x, field d x → A x) ∧ Stable g (field d) := by
  obtain ⟨a,ha⟩ := nonempty
  let f (x : P) := if A x then g x else a
  have mf : Map f := mif t m (const a)
  obtain ⟨d,law⟩ := Twice.store mf
  have sub (x) : A (twice d x) := by
    rw [twice,law]
    unfold f;split
    · exact stable _ (by assumption)
    · exact ha
  refine ⟨d,by rintro _ ⟨x,rfl⟩;exact sub x,?_⟩
  rintro _ ⟨x,rfl⟩
  refine ⟨rd d x,?_⟩
  exact (law _).trans (ite_eq_left (sub x))

theorem extendField {g : P → P} (mg : Map g) (a t : P) (X : P → Prop) (tx : Test X)
    (ha : X a) (ht : X t) (fresh : ¬ X (g t))
    (old : Stable (closeAt g a t) X) (minOld : Minimal (closeAt g a t) X) :
    let Y := fun x => X x ∨ x = g t
    Stable (closeAt g a (g t)) Y ∧ Minimal (closeAt g a (g t)) Y ∧
    (∃ d, ∀ x, field d x ↔ Y x) ∧ (∀ x, X x → Y (g x)) := by
  intro Y
  have nw (x) (h : X x) : x ≠ g t := by
    intro he
    exact fresh (he ▸ h)
  have covers (x) (hx : X x) : Y (g x) := by
    by_cases h : x = t
    · exact Or.inr (congrArg g h)
    · have q := old x hx
      simp [closeAt,h] at q
      exact Or.inl q
  have closed : Stable (closeAt g a (g t)) Y := by
    intro x hx
    by_cases h : x = g t
    · rw [closeAt, ite_eq_left h]
      exact Or.inl ha
    · rw [closeAt,ite_eq_right h]
      exact covers x (Or.resolve_right hx h)
  have minimal : Minimal (closeAt g a (g t)) Y := by
    intro d incl inv
    have toR (h : field d (g t)) : field d a := by
      have q := inv _ h
      simpa [closeAt] using q
    have nonempty : ∃ x, X x ∧ field d x := by
      have h : field d (twice d a) := ⟨a,rfl⟩
      rcases incl _ h with hx|he
      · exact ⟨_,hx,h⟩
      · exact ⟨a,ha,toR (he ▸ h)⟩
    have inter : Stable (closeAt g a t) (fun x => X x ∧ field d x) := by
      rintro x ⟨hx,hf⟩
      refine ⟨old _ hx,?_⟩
      have q := inv _ hf
      rw [closeAt,ite_eq_right (nw x hx)] at q
      by_cases h : x = t
      · subst x
        simpa [closeAt] using toR q
      · simpa [closeAt,h] using q
    obtain ⟨e,sub,ce⟩ := within
      (g:=closeAt g a t) (mif (teq input (const t)) (const a) mg)
      (tand tx (tf (const d) input)) nonempty inter
    have full (x) (hx : X x) : field d x :=
      (sub _ (minOld e (fun u hu => (sub u hu).1) ce x hx)).2
    intro x hx
    rcases hx with h|rfl
    · exact full x h
    · have q := inv _ (full t ht)
      rw [closeAt,ite_eq_right (nw t ht)] at q
      exact q
  obtain ⟨d,sub,cl⟩ := within (g:=closeAt g a (g t))
    (mif (teq input (const (g t))) (const a) mg)
    (tor tx (teq input (const (g t)))) ⟨a,.inl ha⟩ closed
  exact ⟨closed, minimal, ⟨d,fun x => ⟨sub x,minimal d sub cl x⟩⟩, covers⟩

theorem initial {g : P → P} {a : P} {A : P → Prop} (h : A a) :
    ∃ z, Path g a A z := by
  obtain ⟨d,sub,_⟩ := within (const a) (teq input (const a)) ⟨a,rfl⟩ (fun _ _ => rfl)
  have x : field d (twice d a) := ⟨a,rfl⟩
  have base : field d a := by simpa only [sub _ x] using x
  refine ⟨pair d a,?_⟩
  simp only [Path,left,right]
  refine ⟨base,base,fun _ i => (sub _ i).symm ▸ h,?_,?_⟩
  · intro y i
    simpa only [closeAt,ite_eq_left (sub _ i)] using base
  · intro e inc _ y i
    have z : field e (twice e a) := ⟨a,rfl⟩
    rw [sub _ i,← sub _ (inc _ z)]
    exact z

theorem advance {g : P → P} {a z : P} {A : P → Prop} (mg : Map g)
    (cl : Stable g A) (path : Path g a A z) :
    ∃ w, Path g a A w ∧ ∀ x, field (l z) x → field (l w) (g x) := by
  obtain ⟨i,t,sub,old,mi⟩ := path
  by_cases e : field (l z) (g (r z))
  · refine ⟨z,⟨i,t,sub,old,mi⟩,fun x hx => ?_⟩
    by_cases n : x=r z
    · exact n.symm ▸ e
    · simpa only [closeAt,ite_eq_right n] using old x hx
  obtain ⟨st,m,⟨d,eq⟩,cv⟩ := extendField mg a (r z) _ (tf (const _) input) i t e old mi
  refine ⟨pair d (g (r z)),?_⟩
  have ext : field d = fun x => field (l z) x ∨ x = g (r z) := funext fun x => propext (eq x)
  simp only [Path,left,right,ext]
  exact ⟨⟨.inl i,.inr True.intro,by rintro x (hx|rfl);exact sub x hx;exact cl _ (sub _ t),st,m⟩,cv⟩

/-- Select a path extension uniformly, then apply the unanchored law
    again, this time to the class of valid path codes. -/
theorem anchored {g : P → P} (mg : Map g) {A : P → Prop} (ma : Test A)
    (a) (ha : A a) (cl : Stable g A) :
    ∃ e, family e a ∧ (∀ x, family e x → A x) ∧ Stable g (family e) := by
  let R (z w : P) := Path g a A w ∧ ∀ x, field (l z) x → field (l w) (g x)
  have test := pathTest mg a ma
  have t : Test (fun z => R (l z) (r z)) := by
    apply tand (via test projR)
    apply tall
    exact timp (tf (ml (ml projL)) projR) (tf (ml (mr projL)) (comp mg projR))
  obtain ⟨f,m,sel⟩ := select (A:=R) t
  have good (x) (h : Path g a A x) : R x (f x) := sel x (advance mg cl h)
  obtain ⟨e,sub,st⟩ := within m test (initial ha) (fun _ h => (good _ h).1)
  have i : field e (twice e a) := ⟨a,rfl⟩
  refine ⟨e,⟨_,i,(sub _ i).1⟩,?_,?_⟩
  · rintro x ⟨z,j,k⟩
    exact (sub z j).2.2.1 x k
  · rintro x ⟨z,j,k⟩
    exact ⟨_,st _ j,(good z (sub z j)).2 x k⟩

theorem least {g : P → P} (mg : Map g) {A : P → Prop} (ma : Test A)
    (a) (ha : A a) (cl : Stable g A) (x) (hx : reach g a x) : A x := by
  obtain ⟨e,i,sub,st⟩ := anchored mg ma a ha cl
  exact sub x (hx e i st)

@[instance_reducible] def iteration (P : Type) [World P] [Twice P] : Iteration P where
  reach := reach
  start := fun _ _ _ i _ => i
  step := fun _ _ _ h e i c => c _ (h e i c)
  least := fun {_g} m {_A} h => least m h
  uniform := fun m u v => uniform m u v

/-- Carry one truth value along the orbit. The decoding relation is
    fixed before the predicate to be coded is chosen. -/
theorem code {g : P → P} (mg : Map g) (a) {A : P → Prop} (ma : Test A) :
    ∃ e, ∀ x, reach g a x → (family e (pair x p) ↔ A x) := by
  let i (x : P) := if A x then (p : P) else q
  have mi : Map i := mif ma (const _) (const _)
  let G (z : P) := pair (g (l z)) (i (g (l z)))
  let graph (z : P) := z = pair (l z) (i (l z))
  have h : Test graph := teq input (join projL (comp mi projL))
  have m : Map G := join (comp mg projL) (comp mi (comp mg projL))
  obtain ⟨e,i₀,sub,c⟩ := anchored m h (pair a (i a)) (by simp [graph,left])
    (fun x _ => by simp [graph,G,left])
  have inside (x) (hx : reach g a x) : family e (pair x (i x)) := by
    apply least mg (A:=fun x => family e (pair x (i x)))
      (familyTest (const _) (join input mi)) a i₀ _ x hx
    intro y j
    simpa only [G,left] using c _ j
  refine ⟨e,fun x hx => ⟨?_,?_⟩⟩
  · intro f
    have w : p = i x := by simpa only [left] using (inj (sub _ f)).2
    by_cases u : A x
    · exact u
    · exact (sep (P:=P) (w.trans (ite_eq_right u))).elim
  · intro j
    simpa only [i,ite_eq_left j] using inside x hx

@[instance_reducible] def subsets (P : Type) [World P] [Twice P] :
    @Subsets P _ (iteration P) :=
  @Subsets.mk P _ (iteration P) (fun e x => family e (pair x p))
    (familyTest projL (join projR (const p))) (fun {_g} m a {_A} t => code m a t)

end
end Internal.Paths
#print axioms Internal.Paths.iteration
#print axioms Internal.Paths.subsets
