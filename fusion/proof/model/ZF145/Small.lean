import Storage
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]

def B (u x : P) := ∃ t, rd u t = x
def Small (X : P → Prop) := ∃ u, ∀ x, X x → B u x
def tag (x : P) := pair p x
def sh (d x : P) := pair x d
theorem tb {a b : P → P} (u : Map a) (v : Map b) :
    Test (fun x => B (a x) (b x)) :=
  tex (A:=fun x t => rd (a x) t = b x) (teq (read (comp u projL) projR) (comp v projL))
theorem mtag {f : P → P} (h : Map f) : Map (fun x => tag (f x)) := join (const _) h
theorem has_k (x : P) : B (tag x) k := ⟨q,kill x⟩
theorem has_x (x : P) : B (tag x) x := ⟨p,diag _ _⟩
theorem bound (u : P) : Small (B u) := ⟨u,fun _ h => h⟩
theorem singleton (x : P) : Small (fun y => y=x) := ⟨tag x,fun _ e => e.symm ▸ has_x x⟩
theorem Small.mono {X Y : P → Prop} (s : Small X) (e : ∀ x, Y x → X x) : Small Y := by
  obtain ⟨u,f⟩ := s
  exact ⟨u,fun x h => f x (e x h)⟩

open Slices

/-- A factor with no point outside the two triggers is already covered
    by the tag of the second trigger. In this case either trigger can
    activate both coordinates. No finite-cardinality argument is needed. -/
private theorem factor (a : P) :
    ∃ b, (∀ x, B a x → B b x) ∧
      ((∃ x, B b x ∧ x ≠ k ∧ x ≠ yes) ∨ (B b k ∧ B b yes)) := by
  by_cases h : ∃ x, B a x ∧ x ≠ k ∧ x ≠ yes
  · exact ⟨a,fun _ e => e,.inl h⟩
  refine ⟨tag yes,?_,.inr ⟨has_k _,has_x _⟩⟩
  intro x hx
  by_cases e : x=k
  · rw [e];exact has_k _
  by_cases d : x=yes
  · rw [d];exact has_x _
  exact (h ⟨x,hx,e,d⟩).elim

variable [Slices P]
theorem cover (a b : P) : ∃ d, ∀ x y, B a x → B b y →
    ∃ s, B d s ∧ rd s k = x ∧ rd s yes = y := by
  obtain ⟨u,hu,eu⟩ := factor a
  obtain ⟨v,hv,ev⟩ := factor b
  let f (x : P) := if x=k then u else if x=yes then v else tag yes
  have mf : Map f := mif (teq input (const k)) (const u)
    (mif (teq input (const yes)) (const v) (const _))
  obtain ⟨d,st⟩ := store mf
  have fk : f k = u := by simp [f]
  have fy : f yes = v := by simp [f,distinct]
  have mv {x y : P} (hx : Slice.Total rd d x) (hy : B (f x) y) :
      Slice.C rd d x y := Slice.move st const hx hy
  have both (x : P) (hx : Slice.Total rd d x) (e : B (f x) k ∧ B (f x) yes) :
      ∃ t, Slice.C rd d t k ∧ Slice.C rd d t yes := ⟨x,mv hx e.1,mv hx e.2⟩
  have other (x : P) (hx : Slice.Total rd d x) (n : x ≠ k) (o : x ≠ yes) :
      ∃ t, Slice.C rd d t k ∧ Slice.C rd d t yes := by
    apply both x hx
    simp only [f,ite_eq_right n,ite_eq_right o]
    exact ⟨has_k _,has_x _⟩
  have active : ∃ t, Slice.C rd d t k ∧ Slice.C rd d t yes := by
    obtain ⟨x,hx⟩ := Slice.inhabited rd d
    by_cases h : x=k
    · subst x
      rw [← fk] at eu
      rcases eu with ⟨y,h,n,o⟩|h
      · exact other y ⟨_,mv hx h⟩ n o
      · exact both _ hx h
    by_cases g : x=yes
    · subst x
      rw [← fy] at ev
      rcases ev with ⟨y,i,n,o⟩|i
      · exact other y ⟨_,mv hx i⟩ n o
      · exact both _ hx i
    exact other _ hx h g
  obtain ⟨t,hk,hy⟩ := active
  refine ⟨d,fun x y i j => Slice.coordinates st (interpolate (Ne.symm distinct)) hk hy ?_ ?_⟩
  · rw [fk];exact hu _ i
  · rw [fy];exact hv _ j

theorem image {X : P → Prop} (sx : Small X) {f} (mf : Map f) :
    Small (fun y => ∃ x, X x ∧ y = f x) := by
  obtain ⟨a,ha⟩ := sx
  obtain ⟨b,cv⟩ := cover a (tag yes)
  have alt := Slice.eraseOne (B b) (B a) (fun s => rd s k) (fun s => rd s yes)
    k yes (Ne.symm distinct) (by
      rintro x hx y (rfl|rfl)
      · exact cv _ _ hx (has_k _)
      · exact cv _ _ hx (has_x _)) k
  let h (x : P) := f (rd x k)
  let g (x : P) := if x=k then b else tag (h x)
  have mg : Map g := mif (teq input (const k)) (const b)
    (mtag (comp mf (read input (const k))))
  obtain ⟨d,st⟩ := store mg
  obtain ⟨s,_,e⟩ := Slice.imageExcept (p:=p) (a:=b) (k:=k) st const
    (fun x n => by simp only [g,ite_eq_right n]; exact has_k _) (by simp [g]) h
    (fun x n => by simp only [g,ite_eq_right n]; exact diag _ _)
  refine ⟨s,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨t,ht,ne,w⟩ := alt x (ha x hx)
  exact ⟨t,(e t ht ne).trans (congrArg f w)⟩

theorem product {X Y : P → Prop} (sx : Small X) (sy : Small Y) :
    Small (fun t => ∃ x, X x ∧ ∃ y, Y y ∧ t = pair x y) := by
  obtain ⟨a,ha⟩ := sx
  obtain ⟨b,hb⟩ := sy
  obtain ⟨d,cv⟩ := cover a b
  apply (image (bound d) (join (read input (const k)) (read input (const yes)))).mono
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨s,i,e,j⟩ := cv x y (ha x hx) (hb y hy)
  exact ⟨s,i,by rw [e,j]⟩

theorem Small.union {X Y : P → Prop} (sx : Small X) (sy : Small Y) :
    Small (fun x => X x ∨ Y x) := by
  obtain ⟨a,ha⟩ := sx
  obtain ⟨b,hb⟩ := sy
  have m := product (product (bound a) (bound b)) (bound (tag yes))
  apply (image m (mif (teq projR (const k)) (ml projL) (mr projL))).mono
  rintro x (i|i)
  · exact ⟨_,⟨_,⟨x,ha x i,rd b p,⟨p,rfl⟩,rfl⟩,k,has_k _,rfl⟩,by simp only [left,right,ite_true]⟩
  · exact ⟨_,⟨_,⟨rd a p,⟨p,rfl⟩,x,hb x i,rfl⟩,yes,has_x _,rfl⟩,by simp only [left,right,ite_eq_right distinct]⟩

theorem enlarge (a : P) : ∃ b, B b k ∧ ∀ x, B a x → B b x := by
  obtain ⟨b,h⟩ := (bound a).union (singleton k)
  exact ⟨b,h _ (.inr rfl),fun x i => h x (.inl i)⟩

theorem collect {X : P → Prop} {Y : P → P → Prop} (sx : Small X)
    {g} (mg : Map g) (ok : ∀ x, B (g x) k)
    (covers : ∀ x, X x → ∀ y, Y x y → B (g x) y) :
    Small (fun y => ∃ x, X x ∧ Y x y) := by
  obtain ⟨a,ha⟩ := sx
  let f (x : P) := if x=k then a else g x
  have mf : Map f := mif (teq input (const k)) (const a) mg
  obtain ⟨d,st⟩ := store mf
  have c := Slice.collection (k:=k) (a:=a) st const
    (fun x n => by simp only [f,ite_eq_right n];exact ok _) (by simp [f])
  apply ((image (product (bound d) (bound a)) (read projL projR)).union (bound (g k))).mono
  rintro y ⟨x,i,j⟩
  have e := covers x i y j
  by_cases n : x=k
  · subst x;exact .inr e
  obtain ⟨s,v,hs,hv,w⟩ := c x (ha x i) y (by simp only [f,ite_eq_right n];exact e)
  exact .inl ⟨pair s v,⟨s,hs,v,hv,rfl⟩,by rw [left,right,w]⟩
end
end Internal
#print axioms Internal.collect
