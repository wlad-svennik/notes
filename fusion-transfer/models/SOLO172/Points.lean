import Maximal
import Algebra
namespace PointModel
open RawModel Gate42
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

noncomputable section
variable (n : ¬ Generated 2)
def space : Setoid Pos := ⟨(limit n).r,(limit n).laws.equiv⟩
abbrev V := Quotient (space n)
def mk (x : Pos) : V n := Quotient.mk (space n) x
def ev (b : Nat) : V n → V n := Quotient.lift (fun x : Pos => mk n (app b x))
  (fun x y h => Quotient.sound ((limit n).laws.map _ x y h))
def pr : V n → V n → V n :=
  Quotient.lift₂ (fun x y : Pos => mk n (pair x y))
    (fun x y s t h k => Quotient.sound ((limit n).laws.pairing x s y t h k))
def U := ev n 1
def R (s x : V n) := ev n 0 (pr n x s)
def H (x : V n) := R n (mk n pt) x
def d (x y z : V n) := U n (pr n (pr n y x) z)
def tag (x : V n) := R n x (mk n pt)
def left (v : V n) := U n (pr n (tag n (mk n pt)) v)

theorem reps (v : V n) : ∃ x, mk n x = v := by
  induction v using Quotient.ind with | _ a => exact ⟨a,rfl⟩
theorem eqn (x y : Pos) (e : Rel x.val y.val) : mk n x = mk n y :=
  Quotient.sound ((limit n).init x y e)
theorem distinct : mk n vp ≠ mk n hp := fun h => (limit n).safe (Quotient.exact h)

theorem diagonal (x y : V n) : d n x x y = y := by
  obtain ⟨x,rfl⟩ := reps n x
  obtain ⟨y,rfl⟩ := reps n y
  exact (eqn n y (app 1 (pair (pair x x) y)) (pass x.property (refl x.property) y.val)).symm
theorem tag_read (b x y : V n) : U n (pr n (tag n b) (pr n x y)) = x := by
  obtain ⟨x,rfl⟩ := reps n x
  obtain ⟨y,rfl⟩ := reps n y
  obtain ⟨b,rfl⟩ := reps n b
  exact eqn n (app 1 (pair ⟨RawModel.tag b.val,posR _ _⟩ (pair x y))) x
    (lawB y.val b.val x.val x.property)
theorem proj (x y : V n) : left n (pr n x y) = x := tag_read n _ x y

theorem compose (a : Nat) (b : Pos) (x : V n) :
    ev n (an a b.val) x = ev n a (ev n b.val x) := by
  obtain ⟨x,rfl⟩ := reps n x
  exact eqn n (app (an a b.val) x) (app a (app b.val x)) (lawH a x.val b.val b.property)
theorem fork (a : Pos) (b : Nat) (x : V n) :
    ev n (pn a.val b) x = pr n (ev n a.val x) (ev n b x) := by
  obtain ⟨x,rfl⟩ := reps n x
  exact eqn n (app (pn a.val b) x) (pair (app a.val x) (app b x)) (lawY b x.val a.val a.property)
theorem prefixP (a : Pos) (x : V n) :
    ev n (K a.val) x = pr n (mk n a) x := by
  obtain ⟨x,rfl⟩ := reps n x
  exact eqn n (app (K a.val) x) (pair a x) (prepend a.property (refl a.property) x.val)
def rep (f : V n → V n) := ∃ a : Pos, ∀ t, ev n a.val t = f t
theorem pref (x : V n) : rep n (fun t => pr n x t) := by
  obtain ⟨x,rfl⟩ := reps n x
  exact ⟨⟨K x.val,posI _ (Nat.succ_pos _)⟩,prefixP n x⟩
theorem post {f : V n → V n} (e : rep n f) (a) : rep n (fun x => ev n a (f x)) := by
  obtain ⟨b,h⟩ := e
  exact ⟨app a b,fun x => (compose n a b x).trans (congrArg (ev n a) (h x))⟩
theorem identity : rep n (fun x => x) := by
  let t := mk n pt
  have k := post n (pref n (pr n t t)) 1
  obtain ⟨b,h⟩ := k
  exact ⟨b,fun x => (h x).trans (diagonal n t x)⟩
theorem pairRep {f g : V n → V n} (e : rep n f) (q : rep n g) :
    rep n (fun x => pr n (f x) (g x)) := by
  obtain ⟨a,h⟩ := e
  obtain ⟨b,k⟩ := q
  refine ⟨pair a b,fun x => ?_⟩
  exact (fork n a b.val x).trans (by rw [h,k])
theorem composition {f g : V n → V n} (e : rep n f) (q : rep n g) :
    rep n (fun x => f (g x)) := by
  obtain ⟨a,h⟩ := e
  obtain ⟨b,k⟩ := post n q a.val
  exact ⟨b,fun x => (k x).trans (h _)⟩
theorem leftRep : rep n (left n) :=
  post n (pref n (tag n (mk n pt))) 1
theorem constant (x : V n) : rep n (fun _ => x) := by
  obtain ⟨a,h⟩ := composition n (leftRep n) (pref n x)
  exact ⟨a,fun t => (h t).trans (proj n x t)⟩
theorem reverseCollapse (v w : V n) {g} (p : rep n g) :
    d n v w (g w) = d n w v (g v) := by
  obtain ⟨a,h⟩ := p
  rw [← h v,← h w]
  obtain ⟨v,rfl⟩ := reps n v
  obtain ⟨w,rfl⟩ := reps n w
  exact eqn n (app 1 (pair (pair w v) (app a.val w))) (app 1 (pair (pair v w) (app a.val v)))
    (lawP v.val a.val w.val w.property v.property)

theorem collapse (v w : V n) {g} (p : rep n g) :
    d n v w (g v) = d n w v (g w) :=
  (reverseCollapse n v w (constant n (g v))).trans
    ((reverseCollapse n w v p).trans (reverseCollapse n v w (constant n (g w))))

theorem dist (s x y : V n) : R n s (pr n x y) = pr n (R n s x) (R n s y) := by
  obtain ⟨a,h⟩ := constant n y
  have hx : ev n a.val x = y := h x
  rw [← hx]
  obtain ⟨s,rfl⟩ := reps n s
  obtain ⟨x,rfl⟩ := reps n x
  let t := app a.val x
  exact (eqn n (pair (app 0 (pair x s)) (app 0 (pair t s)))
    (app 0 (pair (pair x t) s)) (lawF a.val s.val x.val x.property)).symm
theorem lower (x y : V n) : d n (R n (H n x) x) (H n x) y = R n (H n x) x := by
  obtain ⟨x,rfl⟩ := reps n x
  obtain ⟨y,rfl⟩ := reps n y
  let h := app 0 (pair x pt)
  let v := app 0 (pair x h)
  exact (eqn n v (app 1 (pair (pair h v) y)) (lawJ 0 y.val x.val x.property)).symm
theorem sample (x : V n) : ∃ z, R n (H n z) x = H n x := by
  obtain ⟨x,rfl⟩ := reps n x
  let t : Pos := ⟨T x.val,posE _ _⟩
  exact ⟨mk n t,(eqn n (app 0 (pair x pt)) (app 0 (pair x (app 0 (pair t pt))))
    (lawD 0 0 x.val x.property)).symm⟩

def model : Measured.Algebra (V n) where
  pair := pr n
  read := U n
  one := mk n pt
  r := R n
  ne := ⟨_,_,distinct n⟩
  diagonal := diagonal n
  left := left n
  proj := proj n
  dist := dist n
  sample := sample n
  lower := lower n

theorem projection : (model n).Tagged := fun s x y => tag_read n s x y
theorem storage (f) (e : rep n f) : (model n).Stores f := by
  obtain ⟨b,h⟩ := e
  let k : Pos := ⟨L b.val,posE _ _⟩
  refine ⟨mk n k,?_⟩
  rintro _ ⟨x,rfl⟩
  change R n (H n x) (mk n k) = R n (H n x) (f (H n x))
  rw [← h (H n x)]
  obtain ⟨x,rfl⟩ := reps n x
  let u := app 0 (pair x pt)
  exact (eqn n (app 0 (pair (app b.val u) u)) (app 0 (pair k u))
    (lawA b.val 0 x.val x.property)).symm
end
#print axioms model
#print axioms storage
end PointModel
