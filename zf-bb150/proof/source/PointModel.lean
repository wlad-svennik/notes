import ImagePoints
import Verify

/-! Point semantics. Names need not be extensionally determined by their points.
Neither the interface nor its laws mention machine runs or derivability. -/
namespace Fusion
open CountUp (I E)
open Gate42 RawImage
universe u

structure Model (P : Type u) where
  pt : Nat → P
  act : Nat → P → P
  pair : P → P → P
  sep : pt 0 ≠ pt 1
  app : ∀ f x, pt (an f x) = act f (pt x)
  pairing : ∀ {x}, 0 < x → ∀ y, pt (pn x y) = pair (pt x) (pt y)
  pre : ∀ {i}, 0 < i → ∀ x, act (Q i) x = pair (pt i) x
  left : ∀ x y, act 1 (pair x y) = x
  comp : ∀ f {g}, 0 < g → ∀ x, act (an f g) x = act f (act g x)
  fork : ∀ {f}, 0 < f → ∀ g x, act (pn f g) x = pair (act f x) (act g x)
  inv : ∀ {f}, 0 < f → ∀ x, act f (act (H f) (act f x)) = act f x
  diag : ∀ x y, act 0 (pair (pair x y) x) = y
  coeq : ∀ x y f, act 0 (pair (pair x (act f x)) y) = act 0 (pair (pair x (act f y)) y)
  fused : ∀ {c}, 0 < c → ∀ a x,
    let t := fun b y => act 0 (pair b y)
    let s := t (pt (Q (H c))) (pt (Q a))
    let v := t (pt (Q c)) x
    t (pt (Q c)) (pair s x) = t (act c v) (act a v)

namespace Model
variable {P : Type u} (m : Model P)
def valid (n : Nat) := Tiny.ev (fun a b => m.pt a = m.pt b) n

theorem atom (x y) : m.valid (I x y) ↔ m.pt x = m.pt y := Tiny.atom _ _ _
theorem arrow (x y) : m.valid (E x y) ↔ 1 < y ∧ (m.valid x → m.valid y) :=
  Tiny.arrow _ _ _

theorem rowOne (a b c) (pc : 0<c) : m.valid (rRow1 a b c) := by
  let u := an 0 (pn (Q c) b)
  let s := an 0 (pn (Q (H c)) (Q a))
  apply (m.atom _ _).mpr
  change m.pt (an (an 0 (pn c a)) u) = m.pt (an 0 (pn (Q c) (pn s b)))
  have ps : 0<s := posJ _ (posE _ _)
  rw [m.app, m.comp 0 (show 0<pn c a from posE _ _), m.fork pc,
      m.app 0 (pn (Q c) (pn s b)), m.pairing (show 0<Q c from posE _ _) (pn s b), m.pairing ps]
  unfold u s
  rw [m.app 0, m.pairing (show 0<Q c from posE _ _), m.app 0 (pn (Q (H c)) (Q a)),
      m.pairing (show 0<Q (H c) from posE _ _)]
  exact (m.fused pc a (m.pt b)).symm

theorem rows (a b c) (pc : 0<c) : ∀ n ∈ chunk a b c, m.valid n := by
  intro n hn
  simp only [chunk,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · apply (m.atom _ _).mpr
    change m.pt (d c b (an a b)) = m.pt (d c b (an a c))
    unfold d
    rw [m.app, m.app 0 (pn (pn c (an a c)) b), m.pairing (posE _ _),
      m.pairing (show 0<pn c (an a c) from posE _ _), m.pairing pc, m.pairing pc,
      m.app, m.app]
    exact (m.coeq _ _ _).symm
  · apply (m.atom _ _).mpr
    change m.pt (an 1 (pn c b)) = m.pt c
    rw [m.app,m.pairing pc,m.left]
  · apply (m.atom _ _).mpr
    change m.pt (an (an c (H c)) (an c b)) = m.pt (an c b)
    rw [m.app,m.app c b,m.comp c (show 0 < H c from posI _ pc),m.inv pc]
  · refine (m.arrow _ _).mpr ⟨Tiny.right _ (show 0 < d c b a from posJ _ (posE _ _)),?_⟩
    intro p
    have e := (m.atom b c).mp p
    apply (m.atom _ _).mpr
    change m.pt a = m.pt (an 0 (pn (pn c a) b))
    rw [m.app,m.pairing (posE _ _),m.pairing pc,e,m.diag]
  · apply (m.atom _ _).mpr
    change m.pt (an a (an c b)) = m.pt (an (an a c) b)
    rw [m.app,m.app c b,m.app _ b,m.comp a pc]
  · apply (m.atom _ _).mpr
    change m.pt (pn (an c b) (an a b)) = m.pt (an (pn c a) b)
    rw [m.pairing (posI b pc),m.app,m.app a b,m.app _ b,m.fork pc]
  · refine (m.arrow _ _).mpr ⟨Tiny.gt _ (Tiny.right b pc),?_⟩
    intro u
    refine (m.arrow _ _).mpr ⟨Tiny.right b pc,fun v => (m.atom b c).mpr ?_⟩
    exact ((m.atom b a).mp v).trans ((m.atom c a).mp u).symm
  · exact m.rowOne a b c pc

theorem sound {n} (h : Generated n) : m.valid n := by
  induction h with
  | zero => exact (m.atom 0 0).mpr rfl
  | det _ _ ih ik => exact Tiny.mp _ ih ik
  | row a b c k pc hk =>
    unfold kept at hk
    split at hk
    · exact m.rows a b c pc _ hk
    next p =>
      rcases List.mem_cons.mp hk with rfl|h
      · refine (m.arrow _ _).mpr ⟨Tiny.right _ (posE c b),fun h => (m.atom _ _).mpr ?_⟩
        change m.pt (an (Q a) b) = m.pt (pn c b)
        rw [m.app,m.pre (Nat.pos_of_ne_zero p),m.pairing pc,(m.atom c a).mp h]
      · exact m.rows a b c pc _ h

theorem consistent (M : Model P) : ¬ Generated 2 :=
  fun h => M.sep ((M.atom 0 1).mp (M.sound h))

end Model
open ImagePoints in
def canonical (ng : ¬ Generated 2) : Model V where
  pt := v
  act := ev
  pair := ImagePoints.pair
  sep := nontrivial ng
  app := action
  pairing := pairing
  pre := ImagePoints.prefixMap
  left := left
  comp := comp
  fork := fork
  inv := inverse
  diag := diagonal
  coeq := collapse
  fused := fusion

open NFCS.Binary
theorem blank_iff : Halts compact ⟨0,0,0⟩ ↔ Generated 2 := FusionSearch.table_checked.2.2.2.2
theorem point_equivalence :
    (¬ Halts compact ⟨0,0,0⟩) ↔ ∃ P : Type, Nonempty (Model P) := by
  constructor
  · exact fun n => ⟨_,⟨canonical (mt blank_iff.mpr n)⟩⟩
  · rintro ⟨_,⟨m⟩⟩ h
    exact m.consistent (blank_iff.mp h)
#print axioms point_equivalence
end Fusion
