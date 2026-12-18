import Std
namespace RevRising
structure Sig (A : Type) where
 j : A
 k : A → A
 b : A
 f : A → A → A
 h : A → A → A
variable {A : Type} (s : Sig A)
local infixl:70 " ⋆ " => s.f
def K (x : A) := s.k x
def S := s.b
def T (x y : A) := s.j ⋆ (K s x) ⋆ y
def I := S s ⋆ (S s ⋆ S s ⋆ S s) ⋆ S s
structure Cong (R : A → A → Prop) : Prop where
 refl : ∀ x, R x x
 sym : ∀ ⦃x y⦄, R x y → R y x
 tr : ∀ ⦃x y z⦄, R x y → R y z → R x z
 ap : ∀ ⦃x y u v⦄, R x y → R u v → R (x ⋆ u) (y ⋆ v)
def Proper (R : A → A → Prop) := ¬∀ x y,R x y
def Below (R U : A → A → Prop) := ∀ ⦃a b⦄, R a b → U a b
def Project (R : A → A → Prop) (x y a b : A) := R (T s x y ⋆ a) (T s x y ⋆ b)
def Split (R : A → A → Prop) (x y : A) := R x y ∨ ∀ u v, Project s R x y u v

def comp (a b : A) := S s ⋆ K s a ⋆ b
def G (a : A) := S s ⋆ (comp s (S s) s.j) ⋆ K s (K s a)
def eye := T s s.j s.j
def look (x y w : A) := T s (y ⋆ w) (x ⋆ w)

structure Laws (R : A → A → Prop) : Prop where
 k : ∀ x y, R (K s x ⋆ y) x
 b : ∀ x u v, R (S s ⋆ u ⋆ v ⋆ x) (u ⋆ K s x ⋆ (v ⋆ x))
 diag : ∀ x u, R (T s x x ⋆ u) u
 lens : ∀ x y u, ∃ w, R (look s x y w ⋆ (u ⋆ x)) (T s x y ⋆ (u ⋆ y)) ∨
                       R (look s x y w ⋆ (u ⋆ y)) (T s x y ⋆ (u ⋆ x))

def EquivAt (R : A → A → Prop) (t x y : A) :=
 ∀ u, R (t ⋆ (u ⋆ x)) (t ⋆ (u ⋆ y))
def lower (u z : A) := comp s (S s ⋆ K s u) (S s ⋆ S s ⋆ K s (K s z))

variable {s} {R U : A → A → Prop}
variable (c : Cong s R) (e : Laws s R)
theorem Laws.weaken (v : Laws s R) (i : Below R U) : Laws s U where
 k _ _ := i (v.k _ _)
 b _ _ _ := i (v.b _ _ _)
 diag _ _ := i (v.diag _ _)
 lens x y u := by
   obtain ⟨w,h⟩ := v.lens x y u
   exact ⟨w,h.imp (fun h => i h) (fun h => i h)⟩

include c e
-- The witness may depend on the context. Constants remove that dependence.
theorem reflect (x y u : A) : ∃ w, R (look s x y w ⋆ u) (T s x y ⋆ u) := by
 obtain ⟨w,h⟩ := e.lens x y (K s u)
 refine ⟨w,?_⟩
 rcases h with h|h
 · exact c.tr (c.ap (c.refl _) (c.sym (e.k u x))) (c.tr h (c.ap (c.refl _) (e.k u y)))
 · exact c.tr (c.ap (c.refl _) (c.sym (e.k u y))) (c.tr h (c.ap (c.refl _) (e.k u x)))

theorem witness {x y : A} (h : ∀ w, R (x ⋆ w) (y ⋆ w)) : R x y := by
 have deep (w u : A) : R (look s x y w ⋆ u) u :=
   c.tr (c.ap (c.ap (c.refl _) (h w)) (c.refl _)) (e.diag _ _)
 have test (u : A) : R (T s x y ⋆ u) u := by
   obtain ⟨w,g⟩ := reflect c e x y u
   exact c.tr (c.sym g) (deep w u)
 have g (a : A) := c.tr (test (eye s ⋆ a)) (e.diag s.j a)
 have f (w a : A) := c.tr (deep w (eye s ⋆ a)) (e.diag s.j a)
 obtain ⟨w,p⟩ := e.lens x y (eye s)
 rcases p with p|p
 · exact c.tr (c.sym (f w x)) (c.tr p (g y))
 · exact c.tr (c.sym (g x)) (c.tr (c.sym p) (f w y))

theorem kcon {x y : A} (h : R x y) : R (K s x) (K s y) :=
 witness c e (fun _ => c.tr (e.k _ _) (c.tr h (c.sym (e.k _ _))))

theorem compLaw (a b x : A) : R (comp s a b ⋆ x) (a ⋆ (b ⋆ x)) :=
 c.tr (e.b _ _ _) (c.ap (e.k _ _) (c.refl _))

theorem lowLaw (a u z : A) : R (lower s u z ⋆ a) (K s (u ⋆ (a ⋆ z))) := by
 have g : R (S s ⋆ S s ⋆ K s (K s z) ⋆ a) (S s ⋆ K s a ⋆ K s z) :=
   c.tr (e.b _ _ _) (c.ap (c.refl _) (e.k _ _))
 have fk (p q : A) : R (S s ⋆ K s p ⋆ K s q) (K s (p ⋆ q)) := by
   apply witness c e
   intro w
   exact c.tr (compLaw c e _ _ _) (c.tr (c.ap (c.refl _) (e.k _ _)) (c.sym (e.k _ _)))
 exact c.tr (compLaw c e _ _ _) (c.tr (c.ap (c.refl _) (c.tr g (fk _ _))) (fk _ _))

theorem deepK (x y z w : A) : R (look s (K s x) (K s y) w ⋆ z) (T s y x ⋆ z) :=
 c.ap (c.ap (c.ap (c.refl _) (kcon c e (e.k _ _))) (e.k _ _)) (c.refl _)

theorem invariance (x y z : A) : R (T s (K s x) (K s y) ⋆ z) (T s y x ⋆ z) := by
 obtain ⟨w,h⟩ := reflect c e (K s x) (K s y) z
 exact c.tr (c.sym h) (deepK c e x y z w)

theorem symmetricK (x y : A) : EquivAt s R (T s y x) (K s x) (K s y) := by
 intro u
 obtain ⟨w,h⟩ := e.lens (K s x) (K s y) u
 rcases h with h|h
 · exact c.tr (c.sym (deepK c e x y _ w)) (c.tr h (invariance c e x y _))
 · exact c.tr (c.sym (invariance c e x y _)) (c.tr (c.sym h) (deepK c e x y _ w))

theorem gate (a x y : A) :
    R (G s a ⋆ K s x ⋆ y) (T s (K s x) (K s y) ⋆ a) := by
 have h : R (G s a ⋆ K s x) (S s ⋆ (s.j ⋆ K s (K s x)) ⋆ K s a) :=
   c.tr (e.b _ _ _) (c.ap (compLaw c e _ _ _) (e.k _ _))
 exact c.tr (c.ap h (c.refl _)) (c.tr (e.b _ _ _) (c.ap (c.refl _) (e.k _ _)))

def probe (s : Sig A) (x z : A) :=
  s.f (s.f (S s) (s.f (G s (K s z)) (K s (K s x)))) (K s s.j)

theorem probeLaw (x y z : A) : R (probe s x z ⋆ y) (T s x y ⋆ K s z ⋆ s.j) := by
 have g := c.tr (gate c e (K s z) (K s x) (K s y))
    (c.tr (invariance c e (K s x) (K s y) _) (invariance c e y x _))
 exact c.tr (e.b _ _ _) (c.ap g (e.k _ _))

theorem down (x y z : A) : R (T s x y ⋆ z) (T s x y ⋆ (T s x y ⋆ K s z ⋆ s.j)) := by
 have g (a : A) := c.tr (probeLaw c e (K s y) (K s a) z)
    (c.ap (invariance c e y a (K s z)) (c.refl s.j))
 have f := c.tr (g y) (c.tr (c.ap (e.diag _ _) (c.refl _)) (e.k _ _))
 exact c.tr (c.ap (c.refl _) (c.sym f))
   (c.tr (symmetricK c e y x (probe s (K s y) z)) (c.ap (c.refl _) (g x)))

theorem symmetric (x y : A) : EquivAt s R (T s x y) x y := by
 intro u
 have g (a : A) := c.ap (c.refl (T s x y)) (c.tr (lowLaw c e (K s a) u s.j)
   (kcon c e (c.ap (c.refl _) (e.k _ _))))
 have m := c.tr (c.sym (g x)) (c.tr (c.sym (symmetricK c e y x (lower s u s.j))) (g y))
 exact c.tr (down c e x y _) (c.tr (c.ap (c.refl _) (c.ap m (c.refl s.j))) (c.sym (down c e x y _)))

theorem left {t x y : A} (f : EquivAt s R t x y) (a : A) :
    EquivAt s R t (a ⋆ x) (a ⋆ y) := by
 intro u
 exact c.tr (c.ap (c.refl _) (c.sym (compLaw c e u a x)))
   (c.tr (f (comp s u a)) (c.ap (c.refl _) (compLaw c e u a y)))

theorem right {p q x y : A} (f : EquivAt s R (T s p q) x y) (z : A) :
    EquivAt s R (T s p q) (x ⋆ z) (y ⋆ z) := by
 intro u
 have g (a) := c.ap (c.refl (T s p q)) (lowLaw c e a u z)
 have m := c.tr (c.sym (g x)) (c.tr (f (lower s u z)) (g y))
 exact c.tr (down c e p q _) (c.tr (c.ap (c.refl _) (c.ap m (c.refl s.j))) (c.sym (down c e p q _)))

omit e in
theorem incl (t : A) : Below R (EquivAt s R t) :=
 fun _ _ h _ => c.ap (c.refl _) (c.ap (c.refl _) h)

theorem expand (p q : A) : Cong s (EquivAt s R (T s p q)) where
 refl _ _ := c.refl _
 sym := fun _ _ h u => c.sym (h u)
 tr := fun _ _ _ h k u => c.tr (h u) (k u)
 ap := fun _ b a _ h k u => c.tr (right c e h a u) (left c e k b u)

theorem force (p q : A) : EquivAt s R (T s p q) p q :=
  symmetric c e p q

theorem splitIf (p q : A) (h : ∀ a b, EquivAt s R (T s p q) a b) :
    ∀ a b, Project s R p q a b :=
 fun a b => c.tr (c.ap (c.refl _) (c.sym (e.diag s.j _)))
   (c.tr (h a b (eye s)) (c.ap (c.refl _) (e.diag _ _)))

#print axioms witness
#print axioms symmetric
#print axioms invariance
#print axioms down
#print axioms lowLaw
#print axioms expand
#print axioms force
#print axioms splitIf
end RevRising
namespace RevRising
variable {A : Type} {s : Sig A} {R : A → A → Prop}
theorem distinct (c : Cong s R) (e : Laws s R) (h : Proper R) : ¬R (eye s) (K s (eye s)) := by
 intro p
 have q (x : A) : R x (eye s) :=
    c.tr (c.sym (e.diag s.j x)) (c.tr (c.ap p (c.refl x)) (e.k _ _))
 exact h (fun a b => c.tr (q a) (c.sym (q b)))
theorem finite (c : Cong s R) (e : Laws s R) (h : Proper R) (l : List (A × A)) :
  ∃ U, Below R U ∧ Cong s U ∧ Laws s U ∧ Proper U ∧ ¬U (eye s) (K s (eye s)) ∧
    ∀ a ∈ l, Split s U a.1 a.2 := by
 induction l generalizing R with
 | nil => exact ⟨R,fun _ _ x => x,c,e,h,distinct c e h,by simp⟩
 | cons a l ih =>
   by_cases z : ∀ u v, EquivAt s R (T s a.1 a.2) u v
   · obtain ⟨U,i,d,f,g,m,r⟩ := ih c e h
     exact ⟨U,i,d,f,g,m,by
       intro b hb
       rcases List.mem_cons.mp hb with rfl|hb
       · exact Or.inr (fun _ _ => i (splitIf c e _ _ z _ _))
       · exact r _ hb⟩
   · have k := incl c (T s a.1 a.2)
     obtain ⟨U,i,d,f,g,m,r⟩ := ih (expand c e _ _) (e.weaken k) z
     exact ⟨U,fun _ _ v => i (k v),d,f,g,m,by
       intro b hb
       rcases List.mem_cons.mp hb with rfl|hb
       · exact Or.inl (i (force c e _ _))
       · exact r _ hb⟩
#print axioms finite
def close (s : Sig A) (R : A → A → Prop) : List A → A → A → Prop
 | [] => R
 | t::l => EquivAt s (close s R l) t

def wrap (s : Sig A) : List A → List A → A → A
 | t::l,u::v,x => wrap s l v (s.f t (s.f u x))
 | _,_,x => x

theorem express (l : List A) (x y : A) :
 close s R l x y ↔ ∀ v : List A, v.length = l.length → R (wrap s l v x) (wrap s l v y) := by
 induction l generalizing x y with
 | nil =>
   constructor
   · exact fun p v _ => by cases v <;> exact p
   · exact fun h => h [] rfl
 | cons t l ih =>
   constructor
   · rintro h (_|⟨u,v⟩) len
     · contradiction
     · exact (ih _ _).mp (h u) v (Nat.succ.inj len)
   · intro h u
     exact (ih _ _).mpr (fun v g => h (u::v) (congrArg Nat.succ g))

#print axioms express
end RevRising
namespace RevRising
variable {A : Type} {s : Sig A} {R : A → A → Prop}
variable (s)
local infixl:70 " ⋆ " => s.f
def F := comp s (S s ⋆ K s s.j) (S s)
def W (a b : A) :=
 S s ⋆ (comp s (S s) (comp s (F s) (S s ⋆ K s (G s a)))) ⋆ G s b

variable {s}
local infixl:70 " •ₛ " => s.f
def Total (s : Sig A) : Prop := ∀ x y, Split s Eq x y
variable (e : Laws s Eq)
include e
theorem extensional {a b : A} (v : ∀ z, s.f a z = s.f b z) : a=b :=
 witness (s:=s) (R:=Eq) ⟨Eq.refl,fun _ _ => Eq.symm,fun _ _ _ => Eq.trans,
    fun _ _ _ _ h k => by cases h; cases k; rfl⟩ e v
theorem liftK (u v : A) : s.f (s.f (S s) (K s u)) (K s v) = K s (s.f u v) := by
 apply extensional e
 intro z
 rw [e.b,e.k,e.k,e.k]
theorem cl (a b z : A) : s.f (comp s a b) z = s.f a (s.f b z) := by
 unfold comp
 rw [e.b,e.k]
theorem gl (a x y : A) : s.f (s.f (G s a) (K s x)) y = s.f (T s (K s x) (K s y)) a := by
 unfold G T
 rw [e.b,cl e,e.k,e.b,e.k]
theorem evalW (a b x y : A) :
    s.f (s.f (W s a b) (K s x)) y =
     T s (s.f (T s (K s x) (K s y)) a) (s.f (T s (K s x) (K s y)) b) := by
 unfold W
 rw [e.b,cl e,cl e,liftK e,e.b]
 unfold F
 rw [cl e,e.b,e.k,liftK e,gl e,gl e]
 rfl
theorem k_inj {x y : A} (h : K s x=K s y) : x=y := by
 have v := congrArg (s.f · s.j) h
 rwa [e.k,e.k] at v
theorem weak (sc : Total s) (a b : A) (m : a≠b) :
  (∀ x y, x ≠ y → s.f (s.f (W s a b) (K s x)) y = T s a a) ∧
  (∀ x, s.f (s.f (W s a b) (K s x)) x ≠ T s a a) := by
 constructor
 · intro x y n
   have f := (sc (K s x) (K s y)).resolve_left (fun t => n (k_inj e t))
   rw [evalW e,show s.f (T s (K s x) (K s y)) a = s.f (T s (K s x) (K s y)) b from f a b]
   apply extensional e
   intro z
   rw [e.diag,e.diag]
 · intro x h
   rw [evalW e,e.diag,e.diag] at h
   have f : s.f (T s a b) a = s.f (T s a b) b := (sc a b).resolve_left m a b
   rw [h,e.diag,e.diag] at f
   exact m f
#print axioms weak
end RevRising
