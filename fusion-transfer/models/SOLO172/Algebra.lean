/-
The algebraic part of the comparison, stated after passage to a simple
quotient. This is independent of the machine theorem. The code does not
assert existence of the structure, unroll its graphs, or formalize NF.
-/
namespace Measured

structure Algebra (V : Type) where
  pair : V → V → V
  read : V → V
  r : V → V → V
  one : V
  ne : ∃ x y : V, x ≠ y
  diagonal : ∀ x y, read (pair (pair x x) y) = y
  left : V → V
  proj : ∀ x y, left (pair x y) = x
  dist : ∀ s x y, r s (pair x y) = pair (r s x) (r s y)
  sample : ∀ x, ∃ z, r (r one z) x = r one x
  lower : ∀ x t, read (pair (pair (r one x) (r (r one x) x)) t) = r (r one x) x

namespace Algebra
variable {V : Type} (A : Algebra V)

def H := A.r A.one
def S (s : V) := ∃ a, A.H a = s
def tag (p : V) := ∀ x y, A.read (A.pair p (A.pair x y)) = x
def D (v w t : V) := A.read (A.pair (A.pair w v) t)
def code (v w : V) := A.pair (A.pair v v) w

theorem fst (v w : V) : A.left (A.left (A.code v w)) = v := by
  simp only [code, A.proj]
theorem snd (v w : V) : A.read (A.code v w) = w := A.diagonal v w

theorem tag_ne {p : V} (h : A.tag p) : p ≠ A.pair p p := by
  intro hp
  have cut (x y : V) : A.pair x y = x := by
    have t := h x y
    rw [hp] at t
    rw [A.diagonal] at t
    exact t
  obtain ⟨x,y,n⟩ := A.ne
  have k : A.code x x = A.code x y :=
    (cut (A.pair x x) x).trans (cut (A.pair x x) y).symm
  apply n
  simpa only [A.snd] using congrArg A.read k

theorem strict (x : V) : A.r (A.H x) x ≠ A.H x := by
  intro h
  have e (t : V) : t = A.H x := by
    have u := A.lower x t
    change A.read (A.pair (A.pair (A.H x) (A.r (A.H x) x)) t) = A.r (A.H x) x at u
    rw [h,A.diagonal] at u
    exact u
  obtain ⟨v,w,n⟩ := A.ne
  exact n ((e v).trans (e w).symm)

theorem image_pair (x y : V) : A.H (A.pair x y) = A.pair (A.H x) (A.H y) :=
  A.dist _ _ _
theorem r_code (s x y : V) : A.r s (A.code x y) = A.code (A.r s x) (A.r s y) := by
  simp only [code,A.dist]
theorem image_code (x y : V) : A.H (A.code x y) = A.code (A.H x) (A.H y) :=
  A.r_code _ x y

def Tagged : Prop := ∀ s, A.tag (A.r s A.one)
theorem marker (row : A.Tagged) :
    ∃ m, ∀ s, A.r s m ≠ A.pair (A.r s m) (A.r s m) :=
  ⟨A.one,fun s => A.tag_ne (row s)⟩

def off : Prop := ∀ v w, v ≠ w → ∀ i j, A.D v w i = A.D v w j

def branch (x v w z : V) :=
  A.D (A.D v w (A.r (A.H x) x)) (A.D v w (A.H x)) z

theorem eq_branch (x v z : V) :
    A.branch x v v z = A.r (A.H x) x := by
  unfold branch D
  rw [A.diagonal, A.diagonal]
  exact A.lower x z

theorem ne_branch (simple : A.off) (x v w z : V) (n : v ≠ w) :
    A.branch x v w z = z := by
  unfold branch
  rw [simple v w n (A.r (A.H x) x) (A.H x)]
  exact A.diagonal _ _

def choose (s i j : V) :=
  let d := A.pair i i
  A.left (A.read (A.read (A.pair s (A.code d (A.pair j j)))))

theorem choose_tag (s i j : V) (hs : A.tag s) : A.choose s i j = i := by
  simp only [choose,code,hs _ _,A.diagonal,A.proj]
theorem choose_diag (s i j : V) : A.choose (A.pair s s) i j = j := by
  simp only [choose,code,A.diagonal,A.proj]

def At (x s : V) := A.r s x = A.H x
def Large (P : V → Prop) := ∃ x, ∀ s, A.S s → A.At x s → P s

theorem at_code (x y s : V) : A.At (A.code x y) s ↔ A.At x s ∧ A.At y s := by
  unfold At
  rw [A.r_code,A.image_code]
  constructor
  · intro h
    have l := congrArg (fun t => A.left (A.left t)) h
    have r := congrArg A.read h
    exact ⟨by simpa only [A.fst] using l,by simpa only [A.snd] using r⟩
  · rintro ⟨h,k⟩
    rw [h,k]

theorem frequent (x : V) : A.Large (A.At x) := ⟨x,fun _ _ h => h⟩
theorem proper : ¬ A.Large (fun _ => False) := by
  rintro ⟨x,h⟩
  obtain ⟨z,e⟩ := A.sample x
  exact h _ ⟨z,rfl⟩ e
theorem inter {P Q : V → Prop} (p : A.Large P) (q : A.Large Q) :
    A.Large (fun s => P s ∧ Q s) := by
  obtain ⟨i,h⟩ := p
  obtain ⟨j,k⟩ := q
  refine ⟨A.code i j,fun s hs e => ?_⟩
  obtain ⟨a,b⟩ := (A.at_code _ _ _).mp e
  exact ⟨h s hs a,k s hs b⟩
theorem lift {P Q : V → Prop} (p : A.Large P) (h : ∀ s, A.S s → P s → Q s) :
    A.Large Q := by
  obtain ⟨i,k⟩ := p
  exact ⟨i,fun s hs e => h s hs (k s hs e)⟩
theorem nonprincipal (t : V) : A.Large (fun s => s ≠ t) := by
  by_cases g : A.S t
  · obtain ⟨x,rfl⟩ := g
    exact ⟨x,by rintro s _ p rfl; exact A.strict x p⟩
  · exact ⟨t,by rintro s h _ rfl; exact g h⟩

def Stores (f : V → V) := ∃ k, ∀ s, A.S s → A.r s k = A.r s (f s)
theorem concentration (f : V → V) (h : A.Stores f) :
    ∃ v, A.Large (fun s => A.r s (f s) = v) := by
  obtain ⟨k,e⟩ := h
  refine ⟨A.H k,k,fun s hs p => ?_⟩
  exact (e s hs).symm.trans p

theorem decides (P : V → Prop) [DecidablePred P] (m : V)
    (n : ∀ s, A.r s m ≠ A.pair (A.r s m) (A.r s m))
    (storage : A.Stores (fun s => if P s then m else A.pair m m)) :
    A.Large P ∨ A.Large (fun s => ¬ P s) := by
  obtain ⟨v,q⟩ := A.concentration _ storage
  have a := A.inter q (A.frequent m)
  by_cases h : v = A.H m
  · left
    apply A.lift a
    rintro s _ ⟨i,e⟩
    by_cases ps : P s
    · exact ps
    · rw [ite_eq_right ps,A.dist,h,← show A.r s m = A.H m from e] at i
      exact False.elim (n s i.symm)
  · right
    apply A.lift a
    rintro s _ ⟨i,e⟩ ps
    rw [ite_eq_left ps] at i
    exact h (i.symm.trans e)

-- Internal indices need not be the external Nat type.
theorem no_escape {I : Type} (values : I → V) (inj : ∀ i j, values i = values j → i = j)
    (f : V → V) (storage : A.Stores f) (pick : V → I)
    (correct : A.Large (fun s => A.r s (f s) = values (pick s)))
    (escapes : ∀ i, A.Large (fun s => pick s ≠ i)) : False := by
  obtain ⟨v,q⟩ := A.concentration _ storage
  have eq : A.Large (fun s => values (pick s) = v) :=
    A.lift (A.inter q correct) (fun _ _ e => e.2.symm.trans e.1)
  obtain ⟨k,h⟩ := eq
  obtain ⟨z,ez⟩ := A.sample k
  have hit := h _ ⟨z,rfl⟩ ez
  apply A.proper
  apply A.lift (A.inter (show A.Large (fun s => values (pick s) = v) from ⟨k,h⟩) (escapes (pick (A.H z))))
  exact fun s _ g => g.2 (inj _ _ (g.1.trans hit.symm))


-- Equations used in the simple-quotient argument. The maximal
-- congruence construction itself is a separate mathematical step.
structure Context (f : (V → V) → Prop) : Prop where
  identity : f (fun x => x)
  constant : ∀ v, f (fun _ => v)
  comp : ∀ g h, f g → f h → f (fun x => g (h x))
  left : ∀ v, f (fun x => A.pair x v)
  right : ∀ v, f (fun x => A.pair v x)
  collapse : ∀ v w g, f g → A.D v w (g v) = A.D w v (g w)
  simple : ∀ (q : V → V → Prop), Equivalence q →
    (∀ g, f g → ∀ v w, q v w → q (g v) (g w)) →
    (∀ v w x y, q v w → q x y → q (A.pair v x) (A.pair w y)) →
    (∃ v w, v ≠ w ∧ q v w) → ∀ i j, q i j

theorem payload {f : (V → V) → Prop} (C : A.Context f) : A.off := by
  intro x y n
  let q : V → V → Prop := fun v w => ∀ g, f g → A.D x y (g v) = A.D x y (g w)
  have refl (u : V) : q u u := fun _ _ => rfl
  have symm : ∀ {u v}, q u v → q v u := fun h _ k => (h _ k).symm
  have tr : ∀ {u v w}, q u v → q v w → q u w :=
    fun h l _ k => (h _ k).trans (l _ k)
  have act (g) (p : f g) (v w) (e : q v w) : q (g v) (g w) :=
    fun h s => e _ (C.comp _ _ s p)
  have pairs (v w i j) (vw : q v w) (ij : q i j) : q (A.pair v i) (A.pair w j) :=
    tr (act _ (C.left i) v w vw) (act _ (C.right w) i j ij)
  have key : q x y := by
    intro g h
    exact (C.collapse x y _ h).trans (C.collapse y x _ (C.constant (g y)))
  intro u v
  exact C.simple q ⟨refl,symm,tr⟩ act pairs ⟨x,y,n,key⟩ u v _ C.identity

#print axioms payload
#print axioms eq_branch
#print axioms ne_branch
#print axioms choose_tag
#print axioms choose_diag

#print axioms marker
#print axioms proper
#print axioms inter
#print axioms nonprincipal
#print axioms decides
#print axioms no_escape
end Algebra
end Measured
