import CascadeCanon

namespace Cascade
structure Algebra (V : Type) where
 f : V → V → V
 k : V → V
 b : V
 q : V
 e : V
 n : V
 nontrivial : ∃ x y : V, x ≠ y
 ext : ∀ x y, (∀ u, f x u = f y u) → x = y
 ka : ∀ x u, f (k x) u = x
 ba : ∀ c d x, f (f (f b c) d) x = f (f c (k x)) (f d x)
 identity : ∀ x, f e x = x
 diag : ∀ x u, f (f (f q (k x)) x) u = u
 off : ∀ x y, x ≠ y → ∀ u, f (f (f q (k x)) y) u = n

namespace Algebra
variable {V : Type} (m : Algebra V)
local infixl:70 " ⋆ " => m.f

def row (x : V) := m.q ⋆ m.k x
def comp (x y : V) := m.b ⋆ m.k x ⋆ y
def liftQ := m.b ⋆ m.b ⋆ m.k m.q
def gen := m.comp m.b m.liftQ

theorem compose (x y z : V) : m.comp x y ⋆ z = x ⋆ (y ⋆ z) := by
 unfold comp
 rw [m.ba,m.ka]
theorem action (c d z : V) : m.gen ⋆ c ⋆ d ⋆ z = c ⋆ m.row z ⋆ (d ⋆ z) := by
 have h : m.liftQ ⋆ c = m.comp c m.q := by
   unfold liftQ
   rw [m.ba,m.ka]
   rfl
 rw [gen,m.compose,h,m.ba,m.compose]
 rfl

def UniquePoint (f x : V) := f ⋆ x = m.e ∧ ∀ y, f ⋆ y = m.e → x=y
def Graph (f g : V) :=
 (∃ x, m.UniquePoint f x ∧ ∀ y, g ⋆ y = x) ∨
 ((¬∃ x, m.UniquePoint f x) ∧ g=f)
def Total := ∀ f, ∃ g, m.Graph f g
def Func := ∀ f g h, m.Graph f g → m.Graph f h → g=h
def Select (j : V) := ∀ f, m.Graph f (j ⋆ f)
def Collection := m.Total → m.Func → ∃ j, m.Select j

theorem total : m.Total := by
 intro f
 by_cases r : ∃ x, m.UniquePoint f x
 · obtain ⟨x,h⟩ := r
   exact ⟨m.k x, Or.inl ⟨x,h,m.ka x⟩⟩
 · exact ⟨f, Or.inr ⟨r,rfl⟩⟩
theorem func : m.Func := by
 intro f g h e u
 rcases e with ⟨x,p,a⟩|⟨p,a⟩
 · rcases u with ⟨y,q,b⟩|⟨q,b⟩
   · exact m.ext _ _ (fun t => (a t).trans ((p.2 y q.1).trans (b t).symm))
   · exact (q ⟨x,p⟩).elim
 · rcases u with ⟨y,q,b⟩|⟨q,b⟩
   · exact (p ⟨y,q⟩).elim
   · exact a.trans b.symm
theorem diff (x : V) : m.k x ≠ m.e := by
 intro g
 have h (y) : y=x := (m.identity y).symm.trans ((congrArg (m.f · y) g.symm).trans (m.ka x y))
 obtain ⟨a,b,s⟩ := m.nontrivial
 exact s ((h a).trans (h b).symm)
theorem special (x : V) : m.UniquePoint (m.row x) x := by
 refine ⟨m.ext _ _ (fun y => (m.diag x y).trans (m.identity y).symm),?_⟩
 intro y h
 by_cases ne : x=y
 · exact ne
 have g : m.k m.n = m.e := by
   refine m.ext _ _ (fun z => ?_)
   rw [m.ka,←h]
   exact (m.off _ _ ne z).symm
 exact (m.diff _ g).elim
theorem choice_w : ∃ w : V → V → V, ∀ x y, x ⋆ w x y = y ⋆ w x y → x=y := by
 classical
 have g (x y : V) : ∃ z, x ⋆ z = y ⋆ z → x=y := by
   by_cases h : ∀ z, x ⋆ z = y ⋆ z
   · exact ⟨m.e, fun _ => m.ext _ _ h⟩
   · obtain ⟨u,v⟩ := Classical.not_forall.mp h
     exact ⟨u, fun a => (v a).elim⟩
 exact ⟨fun x y => Classical.choose (g x y),fun x y => Classical.choose_spec (g x y)⟩

variable {m} {j : V} (s : m.Select j)
local infixl:70 " •ₙ " => m.f
include s
theorem chooseK {f x} (p : m.UniquePoint f x) : j •ₙ f = m.k x :=
 m.func _ _ _ (s f) (Or.inl ⟨x,p,m.ka x⟩)
theorem extract (x : V) : j •ₙ m.row x = m.k x :=
 chooseK s (m.special _)
theorem never (f : V) : j •ₙ f ≠ m.e := by
 intro h
 rcases s f with ⟨x,p,_⟩|⟨n,e⟩
 · exact m.diff x ((chooseK s p).symm.trans h)
 · have t : f=m.e := e.symm.trans h
   subst f
   exact n ⟨m.e,m.identity _,fun y v => v.symm.trans (m.identity y)⟩
theorem fixed : j •ₙ j = j :=
 m.func _ _ _ (s j) (Or.inr ⟨fun ⟨x,h⟩ => never s x h.1,rfl⟩)
theorem distinct : j ≠ m.gen := by
 intro p
 obtain ⟨x,y,h⟩ := m.nontrivial
 have g := m.action j (m.row x) y
 rw [←p,fixed s,extract s,extract s,m.ka,m.ka] at g
 exact h g
theorem make : Nonempty (Base V) := by
 obtain ⟨w,g⟩ := m.choice_w
 exact ⟨⟨m.f,j,m.gen,m.n,m.k,m.row,w,fixed s,distinct s,m.ka,extract s,m.action,m.diag,m.off,g⟩⟩
omit s in
theorem noProof (g : m.Collection) : ¬Generated 3 := by
 obtain ⟨_,h⟩ := g m.total m.func
 obtain ⟨v⟩ := make h
 exact exclude v
#print axioms action
#print axioms fixed
#print axioms noProof
end Algebra
end Cascade
