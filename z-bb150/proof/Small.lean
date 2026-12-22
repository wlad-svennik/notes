import Storage

namespace Internal
open World Classical
noncomputable section
variable {P : Type} [World P]
def Small (A : P → Prop) := ∃ a f, Map f ∧ ∀ x, A x → ∃ y, B a y ∧ f y = x
def tag (x : P) := pair p x
def sh (d x : P) := pair x d
theorem tb {a b : P → P} (u : Map a) (v : Map b) :
    Test (fun x => B (a x) (b x)) :=
  tex (A:=fun x t => rd (a x) t = b x) (teq (read (comp u projL) projR) (comp v projL))
theorem has_k (x : P) : B (tag x) k := ⟨q,kill x⟩
theorem has_x (x : P) : B (tag x) x := ⟨p,diag _ _⟩
theorem bound (u : P) : Small (B u) := ⟨u,_,input,fun x h => ⟨x,h,rfl⟩⟩
theorem Small.mono {X Y : P → Prop} (s : Small X) (e : ∀ x, Y x → X x) : Small Y := by
  obtain ⟨a,f,m,h⟩ := s
  exact ⟨a,f,m,fun x i => h x (e x i)⟩
theorem singleton (x : P) : Small (fun y => y=x) :=
  (bound (tag x)).mono (by rintro _ rfl;exact has_x _)
theorem image {A : P → Prop} (sx : Small A) {f} (mf : Map f) :
    Small (fun y => ∃ x, A x ∧ y = f x) := by
  obtain ⟨a,u,t,h⟩ := sx
  refine ⟨a,_,comp mf t,?_⟩
  rintro _ ⟨x,i,rfl⟩
  obtain ⟨y,j,rfl⟩ := h x i
  exact ⟨y,j,rfl⟩

def L (h s : P) := l (rd s h)
def L2 (h i z : P) := L h (L i z)
theorem mL {a b : P → P} (m : Map a) (n : Map b) : Map (fun z => L (a z) (b z)) :=
  ml (read n m)
theorem mL2 {a b c : P → P} (m : Map a) (n : Map b) (o : Map c) :
    Map (fun z => L2 (a z) (b z) (c z)) := mL m (mL n o)
theorem third (x y : P) : ∃ z, z ≠ x ∧ z ≠ y := by
  obtain ⟨a,ha⟩ := other (l x)
  obtain ⟨b,hb⟩ := other (r y)
  exact ⟨pair a b,fun e => ha ((left _ _).symm.trans (congrArg l e)),
    fun e => hb ((right _ _).symm.trans (congrArg r e))⟩
theorem xin (d t : P) : ∃ v, X d t v := ⟨_,_,⟨p,rfl⟩,rfl⟩
theorem move {d t a v u : P} (st : Store d t a) (hv : X d t v) (hu : B a u) :
    X d v (pair u v) := by
  obtain ⟨y,rfl⟩ := hu
  obtain ⟨s,i,h⟩ := st (const y)
  exact ⟨s,i,h _ hv⟩
theorem single {d t a v : P} (st : Store d t a) (hv : X d t v) (x) (hx : B a x) :
    ∃ s, B d s ∧ L v s = x := by
  obtain ⟨s,i,h⟩ := move st hv hx
  exact ⟨s,i,by rw [L,h,left]⟩

variable [Slices P]
theorem fixed (a : P) : ∃ d, ∀ t, Store d t a := Slices.store p (const a)

theorem two (a b : P) : ∃ d u v, Store d u a ∧ Store d v b := by
  obtain ⟨x,hx⟩ := other b
  obtain ⟨y,hy⟩ := other x
  let z := D x y p
  suffices ∃ f, Map f ∧ f (f x)=a ∧ f z=b by
    obtain ⟨f,m,i,j⟩ := this
    obtain ⟨d,h⟩ := Slices.store x m
    have u : Store d x (f (D x x (f x))) := h x
    have v : Store d y (f (D x y (f y))) := h y
    rw [show D x x (f x) = f x from diag _ _,i] at u
    rw [Slices.off x y (Ne.symm hy) (f y) p,show D x y p = z from rfl,j] at v
    exact ⟨d,x,y,u,v⟩
  by_cases e : z=x
  · exact ⟨_,mif (teq input (const x)) (const b) (const a),
      by simp [Ne.symm hx],by simp [e]⟩
  obtain ⟨w,i,j⟩ := third x z
  exact ⟨_,mif (teq input (const x)) (const w)
    (mif (teq input (const z)) (const b) (const a)),by simp [i,j],by simp [e]⟩

theorem cover (a b : P) : ∃ e h k i j, ∀ x y, B a x → B b y →
    ∃ s, B e s ∧ L2 h i s = x ∧ L2 k j s = y := by
  obtain ⟨d,u,v,c,g⟩ := two a b
  obtain ⟨h,m⟩ := xin d u
  obtain ⟨w,n⟩ := xin d v
  obtain ⟨e,t⟩ := fixed d
  obtain ⟨r,o⟩ := xin e p
  by_cases split : ∃ i j, X e r i ∧ X e r j ∧ i ≠ j
  · obtain ⟨i,j,hi,hj,ne⟩ := split
    refine ⟨e,h,w,i,j,?_⟩
    intro x y hx hy
    obtain ⟨x',⟨l1,rfl⟩,ex⟩ := single c m x hx
    obtain ⟨y',⟨l2,rfl⟩,ey⟩ := single g n y hy
    obtain ⟨s,hs,q⟩ := t r (mif (teq input (const i)) (const l1) (const l2))
    refine ⟨s,hs,?_,?_⟩
    · simp [L2,L,q _ hi,left];exact ex
    · simp [L2,L,q _ hj,left,Ne.symm ne];exact ey
  · let j := rd (rd e p) r
    refine ⟨e,h,w,j,j,?_⟩
    intro x y hx hy
    obtain ⟨x',ix,ex⟩ := single c m x hx
    obtain ⟨y',iy,ey⟩ := single g n y hy
    have eq : x'=y' := Classical.byContradiction fun ne =>
      split ⟨_,_,move (t p) o ix,move (t p) o iy,fun e => ne (inj e).1⟩
    subst y'
    obtain ⟨s,hs,f⟩ := single (t r) (show X e r j from ⟨_,⟨p,rfl⟩,rfl⟩) x' ix
    exact ⟨s,hs,by rw [L2,f,ex],by rw [L2,f,ey]⟩

theorem product {X Y : P → Prop} (sx : Small X) (sy : Small Y) :
    Small (fun t => ∃ x, X x ∧ ∃ y, Y y ∧ t = pair x y) := by
  obtain ⟨a,f,m,u⟩ := sx
  obtain ⟨b,g,n,v⟩ := sy
  obtain ⟨e,h,w,i,j,c⟩ := cover a b
  apply (image (bound e) (join (comp m (mL2 (const h) (const i) input))
    (comp n (mL2 (const w) (const j) input)))).mono
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨x',ix,rfl⟩ := u _ hx
  obtain ⟨y',iy,rfl⟩ := v _ hy
  obtain ⟨s,is,ex,ey⟩ := c x' y' ix iy
  exact ⟨s,is,by rw [ex,ey]⟩

theorem Small.union {X Y : P → Prop} (sx : Small X) (sy : Small Y) :
    Small (fun x => X x ∨ Y x) := by
  obtain ⟨a,f,m,u⟩ := sx
  obtain ⟨b,g,n,v⟩ := sy
  have z := product (product (bound a) (bound b)) (bound (tag yes))
  apply (image z (mif (teq projR (const k)) (comp m (ml projL)) (comp n (mr projL)))).mono
  rintro x (i|i)
  · obtain ⟨x',h,rfl⟩ := u _ i
    exact ⟨_,⟨_,⟨x',h,rd b p,⟨p,rfl⟩,rfl⟩,k,has_k _,rfl⟩,by simp only [left,right,ite_true]⟩
  · obtain ⟨y',h,rfl⟩ := v _ i
    exact ⟨_,⟨_,⟨rd a p,⟨p,rfl⟩,y',h,rfl⟩,yes,has_x _,rfl⟩,by simp only [left,right,ite_eq_right distinct]⟩
end
end Internal
#print axioms Internal.cover
