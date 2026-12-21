/-
  R. Gutin. From the checked numerical rows to the point interpretation.
  This file specializes to the 145-state ZF program. The rules are written independently
  in the notation of the paper and checked by definitional equality.
-/
import Verify
namespace Points
open CountUp (I E)
open Gate42 (Generated)
set_option maxHeartbeats 2500000

def ap (f x : Nat) := I x f
def pr (x y : Nat) := E y x
def Q (x : Nat) := pr 0 x
def H (x : Nat) := ap x 0
def T (x y : Nat) := ap 0 (pr x y)
def D (x y t : Nat) := T (pr x t) y
def storage (a b c : Nat) :=
  let d := Q c
  let s := T d (Q (pr c b))
  let v := T (T d a) b
  I (T s v) (ap (T c b) v)
def off (a b c : Nat) := I (D c b (ap a c)) (D c b (ap a b))
def fork (a b c : Nat) := I (pr (ap c b) (ap a b)) (ap (pr c a) b)
def comp (a b c : Nat) := I (ap (ap a c) b) (ap a (ap c b))
def inv (a b c : Nat) := I (ap c b) (ap (ap c (H c)) (pr (ap c b) a))
def diag (a b c : Nat) := E (I b c) (I a (D c b a))
def pref (a b c : Nat) := E (I c a) (I (ap (Q a) b) (pr c b))
def common (a b c : Nat) := E (I c a) (E (I b a) (I b c))
def body (a b c : Nat) := [pref a b c, diag a b c, inv a b c, comp a b c,
   fork a b c, off a b c, storage a b c]

theorem asWritten (a b c : Nat) :
    Gate42.kept a b c = if a = 0 then body a b c else common a b c :: body a b c := rfl

private theorem useRow {a b c n : Nat} (hc : 0 < c) (h : n ∈ body a b c) : Generated n := by
  apply Generated.row a b c n hc
  rw [asWritten]
  split
  · exact h
  · exact List.mem_cons_of_mem _ h

theorem row1 (a b c : Nat) (hc : 0 < c) : Generated (storage a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row2 (a b c : Nat) (hc : 0 < c) : Generated (off a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row3 (a b c : Nat) (hc : 0 < c) : Generated (fork a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row4 (a b c : Nat) (hc : 0 < c) : Generated (comp a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row5 (a b c : Nat) (hc : 0 < c) : Generated (inv a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row6 (a b c : Nat) (hc : 0 < c) : Generated (diag a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row7 (a b c : Nat) (hc : 0 < c) : Generated (pref a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row8 (a b c : Nat) (hc : 0 < c) (ha : 0 < a) : Generated (common a b c) := by
  apply Generated.row a b c _ hc
  rw [asWritten, ite_eq_right (Nat.ne_of_gt ha)]
  exact List.mem_cons_self

def Related (x y : Nat) := Generated (I x y)
theorem apPos {c : Nat} (hc : 0 < c) (b : Nat) : 0 < ap c b :=
  Nat.lt_of_lt_of_le (by omega : 0 < 2*c) (CountUp.le_right b c)
theorem argPos (c : Nat) {b : Nat} (hb : 0 < b) : 0 < ap c b :=
  Nat.lt_of_lt_of_le (by omega : 0 < 2*b) (CountUp.le_left b c)
theorem prpos (x y : Nat) : 0 < pr x y := Nat.succ_pos _
theorem tpos (x y : Nat) : 0 < T x y := argPos 0 (prpos _ _)
theorem dpos (x y t : Nat) : 0 < D x y t := tpos _ _
variable {a b c x y : Nat}

theorem join (hc : 0 < c) (ha : 0 < a)
    (l : Related c a) (r : Related b a) : Related b c :=
  Generated.det (Generated.det (row8 a b c hc ha) l) r

theorem gate (a : Nat) (h : Related b c) (hc : 0 < c) : Related a (D c b a) :=
  Generated.det (row6 a b c hc) h

theorem pre (b : Nat) (h : Related c a) (hc : 0 < c) (_ha : 0 < a) :
    Related (ap (Q a) b) (pr c b) := Generated.det (row7 a b c hc) h

theorem reflPos (hx : 0 < x) : Related x x := by
  have s : Related (ap 1 1) (ap (ap 1 (H 1)) (pr (ap 1 1) 1)) := row5 1 1 1 (by decide)
  have t := join (by decide) (by decide) s s
  have u := gate x t (by decide)
  exact join hx (dpos _ _ _) u u

theorem symmPos (hx : 0 < x) (hy : 0 < y) (h : Related x y) : Related y x :=
  join hx hy h (reflPos hy)
theorem app (a : Nat) (h : Related b c) (hc : 0 < c) : Related (ap a b) (ap a c) := by
  have u : Related (D c b (ap a c)) (D c b (ap a b)) := row2 a b c hc
  exact join (argPos a hc) (dpos _ _ _) (gate _ h hc)
    (join (dpos _ _ _) (dpos _ _ _) u (gate _ h hc))

theorem pairSecond (ha : 0 < a) (h : Related b c) (hc : 0 < c) :
    Related (pr a b) (pr a c) := by
  have u := pre b (reflPos ha) ha ha
  have v := pre c (reflPos ha) ha ha
  have hb : 0 < ap (Q a) b := apPos (prpos _ _) _
  have ht : 0 < ap (Q a) c := apPos (prpos _ _) _
  exact join (prpos _ _) ht (symmPos ht (prpos _ _) v)
    (join ht hb (symmPos hb ht (app (Q a) h hc)) (symmPos hb (prpos _ _) u))

theorem pairFirst (h : Related b c) (hb : 0 < b) (hc : 0 < c) (a : Nat) :
    Related (pr b a) (pr c a) := by
  have hp : 0 < ap (Q c) a := apPos (prpos _ _) _
  exact join (prpos _ _) hp (symmPos hp (prpos _ _) (pre a (reflPos hc) hc hc))
    (symmPos hp (prpos _ _) (pre a h hb hc))

def z := D 1 1 0
theorem zp : 0 < z := dpos _ _ _
theorem zero : Related 0 z := gate 0 (reflPos (by decide : 0 < 1)) (by decide)
theorem uniqueZero (h : Related 0 x) (hx : 0 < x) : Related z x := by
  have u : Related z (D 1 1 x) :=
    app 0 (pairFirst (pairSecond (by decide : 0 < 1) h hx) (prpos 1 0) (prpos 1 x) 1) (prpos (pr 1 x) 1)
  exact join hx (dpos _ _ _) (gate x (reflPos (by decide : 0 < 1)) (by decide)) u

def rep (x : Nat) := if x = 0 then z else x
theorem repPos (x : Nat) : 0 < rep x := by
  unfold rep
  split
  · exact zp
  · omega
theorem repEq (hx : 0 < x) : rep x = x := by simp [rep,Nat.ne_of_gt hx]
theorem repRel (x : Nat) : Related x (rep x) := by
  by_cases h : x = 0
  · subst x
    exact zero
  · rw [repEq (by omega : 0 < x)]
    exact reflPos (by omega)
theorem transPos (hy : 0 < y) (hc : 0 < c) (h : Related x y) (g : Related y c) :
    Related x c := join hc hy (symmPos hy hc g) h

def names : Setoid Nat where
  r i j := Related (rep i) (rep j)
  iseqv := {
    refl := fun i => reflPos (repPos i)
    symm := fun {i j} h => symmPos (repPos i) (repPos j) h
    trans := fun {_i j k} h g => transPos (repPos j) (repPos k) h g }

abbrev Point := Quotient names
def pt (x : Nat) : Point := Quotient.mk names x
theorem same (h : Related x y) (hy : 0 < y) : pt x = pt y := by
  apply Quotient.sound
  change Related (rep x) (rep y)
  rw [repEq hy]
  by_cases hx : x = 0
  · subst x
    exact uniqueZero h hy
  · rw [repEq (by omega : 0 < x)]
    exact h

theorem exactRep (h : pt x = pt y) : Related (rep x) (rep y) := Quotient.exact h

/-- The target holds exactly when the two distinguished points coincide. -/
theorem target : Generated 2 ↔ pt 0 = pt 1 := by
  constructor
  · intro h
    exact same (x:=0) (y:=1) h (by decide)
  · intro e
    have g : Related z 1 := exactRep e
    exact transPos zp (by decide : 0 < 1) zero g

open NFCS.Binary
theorem literal_halts : Halts compact ⟨0,0,0⟩ ↔ pt 0 = pt 1 :=
  FusionSearch.table_checked.2.2.2.2.trans target

def act (f : Nat) (x : Point) : Point :=
  Quotient.liftOn x (fun n => pt (ap f (rep n))) (by
    intro i j h
    exact same (app f h (repPos j)) (argPos f (repPos j)))

theorem action (f n : Nat) : act f (pt n) = pt (ap f n) :=
  Eq.symm (same (app f (repRel n) (repPos n)) (argPos f (repPos n)))

def pair (x y : Point) : Point :=
  Quotient.liftOn₂ x y (fun m n => pt (pr (rep m) (rep n))) (by
    intro i j k l h g
    exact Eq.trans (same (pairFirst h (repPos i) (repPos k) (rep j)) (prpos _ _))
      (same (pairSecond (repPos k) g (repPos l)) (prpos _ _)))

theorem pairPoint (hx : 0 < x) (y : Nat) : pair (pt x) (pt y) = pt (pr x y) := by
  change pt (pr (rep x) (rep y)) = pt (pr x y)
  rw [repEq hx]
  exact Eq.symm (same (pairSecond hx (repRel y) (repPos y)) (prpos _ _))

def readT (x y : Point) := act 0 (pair x y)
def gateD (x y t : Point) := readT (pair x t) y

theorem readPoint {x y : Nat} (hx : 0 < x) (_hy : 0 < y) :
    readT (pt x) (pt y) = pt (T x y) := by
  unfold readT
  rw [pairPoint hx y, action]
  rfl

theorem DPoint (hc : 0 < c) (hb : 0 < b) (a : Nat) :
    gateD (pt c) (pt b) (pt a) = pt (D c b a) := by
  unfold gateD
  rw [pairPoint hc, readPoint (prpos _ _) hb]
  rfl

theorem hasRep (x : Point) : ∃ n : Nat, 0 < n ∧ x = pt n := by
  refine Quotient.inductionOn x ?_
  intro n
  exact ⟨rep n,repPos n,same (repRel n) (repPos n)⟩

theorem diagonal (x t : Point) : gateD x x t = t := by
  obtain ⟨n,hn,rfl⟩ := hasRep x
  obtain ⟨m,_,rfl⟩ := hasRep t
  rw [DPoint hn hn]
  exact Eq.symm (same (gate m (reflPos hn) hn) (dpos _ _ _))

theorem compatibility (a : Nat) (x y : Point) :
    gateD x y (act a x) = gateD x y (act a y) := by
  obtain ⟨c,hc,rfl⟩ := hasRep x
  obtain ⟨b,hb,rfl⟩ := hasRep y
  rw [action,action,DPoint hc hb,DPoint hc hb]
  exact same (row2 a b c hc) (dpos _ _ _)

theorem prefixAction (hc : 0 < c) (t : Point) :
    act (Q c) t = pair (pt c) t := by
  obtain ⟨b,_,rfl⟩ := hasRep t
  rw [action,pairPoint hc]
  exact same (pre b (reflPos hc) hc hc) (prpos _ _)

theorem forkAction (hc : 0 < c) (a : Nat) (t : Point) :
    act (pr c a) t = pair (act c t) (act a t) := by
  obtain ⟨b,_,rfl⟩ := hasRep t
  rw [action,action,action,pairPoint (apPos hc _)]
  exact Eq.symm (same (row3 a b c hc) (apPos (prpos _ _) _))

theorem compAction (a : Nat) (hc : 0 < c) (t : Point) :
    act (ap a c) t = act a (act c t) := by
  obtain ⟨b,_,rfl⟩ := hasRep t
  rw [action,action,action]
  exact same (row4 a b c hc) (argPos a (apPos hc _))

theorem preimage (hc : 0 < c) (t y : Point) :
    act c (act (H c) (pair (act c t) y)) = act c t := by
  obtain ⟨b,_,rfl⟩ := hasRep t
  obtain ⟨a,_,rfl⟩ := hasRep y
  rw [H, ← compAction c (apPos hc 0), action, pairPoint (apPos hc _), action]
  exact Eq.symm (same (row5 a b c hc) (apPos (apPos hc _) _))

theorem prefixInjective (x u v : Point) (h : pair x u = pair x v) : u = v := by
  calc u = readT (pair x u) x := (diagonal x u).symm
       _ = readT (pair x v) x := by rw [h]
       _ = v := diagonal x v

def ident := ap (H (Q 1)) (pr (Q 1) (Q 1))
theorem identPos : 0 < ident := argPos _ (prpos _ _)
theorem identAction (t : Point) : act ident t = t := by
  have hj : 0 < Q 1 := prpos _ _
  have h := preimage hj t (act (Q 1) t)
  unfold ident
  rw [compAction _ (prpos _ _), forkAction hj]
  apply prefixInjective (pt 1)
  rw [← prefixAction (by decide : 0 < 1), ← prefixAction (by decide : 0 < 1)]
  exact h

def left (x : Point) := act (H ident) x
def right (x : Point) := readT x (left x)
theorem leftPair (x y : Point) : left (pair x y) = x := by
  have h := preimage identPos x y
  simp only [identAction] at h
  exact h
theorem rightPair (x y : Point) : right (pair x y) = y := by
  unfold right
  rw [leftPair]
  exact diagonal x y

theorem positiveName (a : Nat) : ∃ c, 0 < c ∧ ∀ t, act c t = act a t := by
  refine ⟨ap a ident, argPos _ identPos, ?_⟩
  intro t
  rw [compAction _ identPos,identAction]

theorem constantName (x : Point) : ∃ c, 0 < c ∧ ∀ t, act c t = x := by
  obtain ⟨a,ha,rfl⟩ := hasRep x
  refine ⟨ap (H ident) (Q a), argPos _ (prpos _ _), ?_⟩
  intro t
  rw [compAction _ (show 0 < Q a from prpos _ _),prefixAction ha]
  exact leftPair _ _

theorem rightName : ∃ c, 0 < c ∧ ∀ t, act c t = right t := by
  let h := H ident
  let j := pr ident h
  have hp : 0 < j := prpos _ _
  refine ⟨ap 0 j, argPos _ hp, ?_⟩
  intro t
  rw [compAction _ hp]
  unfold j
  rw [forkAction identPos,identAction]
  rfl

theorem inverseOnRange (a : Nat) :
    ∃ b, 0 < b ∧ ∀ t, act a (act b (act a t)) = act a t := by
  obtain ⟨c,hc,h⟩ := positiveName a
  refine ⟨ap (H c) (pr ident ident), argPos _ (prpos _ _), ?_⟩
  intro t
  rw [compAction _ (prpos _ _),forkAction identPos,identAction]
  have e := preimage hc t (act c t)
  simp only [h] at e
  exact e

theorem readPointRightZero {x : Nat} (hx : 0 < x) (y : Nat) :
    readT (pt x) (pt y) = pt (T x y) := by
  unfold readT
  rw [pairPoint hx y, action]
  rfl

theorem storagePoint (hc : 0 < c) (b : Nat) (t : Point) :
    let d := pt (Q c)
    let s := readT d (pt (Q (pr c b)))
    let v := readT (readT d t) (pt b)
    readT s v = readT (act c v) (act b v) := by
  obtain ⟨a,ha,rfl⟩ := hasRep t
  dsimp only
  have hcq : 0 < Q c := prpos _ _
  rw [readPointRightZero hcq (Q (pr c b)), readPoint hcq ha,
      readPointRightZero (tpos _ _) b, readPoint (tpos _ _) (tpos _ _)]
  unfold readT
  rw [← forkAction hc,← compAction _ (prpos _ _),action]
  exact same (row1 a b c hc) (apPos (tpos _ _) _)

/-- The raw equation gives simultaneous evaluations for all inputs of
    the first reader. This result does not use the simple quotient. -/
theorem rawSlices (a : Nat) :
    ∃ d : Point, ∀ b : Nat, ∃ z : Point, ∀ y : Point,
      let v := readT (readT d y) (pt b)
      readT (readT d z) v = readT (act a v) (act b v) := by
  obtain ⟨c,hc,eqc⟩ := positiveName a
  refine ⟨pt (Q c),fun b => ⟨pt (Q (pr c b)),?_⟩⟩
  intro y
  dsimp only
  rw [← eqc]
  exact storagePoint hc b y

#print axioms rawSlices
#print axioms literal_halts
#print axioms compatibility
#print axioms preimage
#print axioms leftPair
#print axioms rightName
#print axioms inverseOnRange
#print axioms storagePoint
end Points

/-
  Section ZF 1. Work after the congruence quotient. Def specifies which
  unary maps are definable, so this argument never asserts that arbitrary
  functions on the entire domain have names. The hypotheses about names
  and closure are the precise interface to the informal simplicity proof.
-/
namespace Slice
variable {X : Type} (T pair : X → X → X)
def B (a z : X) := ∃ y, T a y = z
def C (d t v : X) := ∃ u, B T d u ∧ T u t = v
def Total (d v : X) := ∃ t, C T d t v

def Stores (D : (X → X) → Prop) (f : X → X) (d : X) :=
  ∀ t g, D g → ∃ s, B T d s ∧ ∀ v, C T d t v → T s v = T (f v) (g v)

structure Names (D : (X → X) → Prop) where
  pt : Nat → X
  F : Nat → X → X
  i : Nat
  ip : 0 < i
  ident : ∀ t, F i t = t
  appPt : ∀ a b, pt (Points.ap a b) = F a (pt b)
  comp : ∀ a b, 0 < b → ∀ y, F (Points.ap a b) y = F a (F b y)
  pairPt : ∀ a b, 0 < a → pt (Points.pr a b) = pair (pt a) (pt b)
  fork : ∀ a b, 0 < a → ∀ y, F (Points.pr a b) y = pair (F a y) (F b y)
  pre : ∀ a, 0 < a → ∀ y, F (Points.Q a) y = pair (pt a) y
  row : ∀ c b, 0 < c → ∀ y,
    let d := pt (Points.Q c)
    let v := T (T d y) (pt b)
    T (T d (pt (Points.Q (Points.pr c b)))) v = T (F c v) (F b v)
  two : ∀ x y u v : X, x ≠ y → ∃ a, 0 < a ∧ F a x = u ∧ F a y = v
  extendGraph : ∀ j, 0 < j → pt j ≠ F j (pt i) → ∀ x g, D g →
    ∃ a, 0 < a ∧ F a (pair (pt i) (pt j)) = x ∧
      ∀ y, F a (pair y (F j y)) = g y

variable {T pair} {D : (X → X) → Prop}
theorem exception (N : Names T pair D) (p q : X) (pq : p ≠ q)
    (gate : ∀ y, T (pair p y) p = y) :
    ∃ j, 0 < j ∧ N.pt j ≠ N.F j (N.pt N.i) := by
  apply Classical.byContradiction
  intro h
  let r := N.pt N.i
  have normal (j) (hj : 0 < j) : N.pt j = N.F j r :=
    Classical.byContradiction (fun hn => h ⟨j,hj,hn⟩)
  have qt (j) (hj : 0 < j) : N.pt (Points.Q j) = pair (N.pt j) r :=
    (normal _ (Points.prpos _ _)).trans (N.pre _ hj r)
  have sameKey (x t y : X) (a b : Nat) (ha : 0 < a) (hb : 0 < b)
      (ea : N.F a r = x) (eb : N.F b r = t) :
      let v := T (T (pair x r) y) t
      T (T (pair x r) (pair (pair x t) r)) v = T (N.F a v) (N.F b v) := by
    have step := N.row a b ha y
    dsimp only at step ⊢
    rw [qt a ha, qt _ (Points.prpos _ _), N.pairPt _ _ ha, normal a ha,
        normal b hb, ea, eb] at step
    exact step
  have collapsed (x y t : X) : T (T (pair x r) y) t = r := by
    let v := T (T (pair x r) y) t
    apply Classical.byContradiction
    intro hn
    have hrv : r ≠ v := Ne.symm hn
    obtain ⟨a,ha,ea,fa⟩ := N.two r v x (pair p p) hrv
    obtain ⟨a',ha',ea',fa'⟩ := N.two r v x (pair p q) hrv
    obtain ⟨b,hb,eb,fb⟩ := N.two r v t p hrv
    have e : T (N.F a v) (N.F b v) = T (N.F a' v) (N.F b v) :=
      (sameKey x t y a b ha hb ea eb).symm.trans (sameKey x t y a' b ha' hb ea' eb)
    rw [fa,fa',fb,gate,gate] at e
    exact pq e
  have trivialT (x t : X) : T x t = r := by
    obtain ⟨w,hw⟩ : ∃ w : X, r ≠ w := by
      by_cases hr : r = p
      · exact ⟨q,by rw [hr]; exact pq⟩
      · exact ⟨p,hr⟩
    obtain ⟨i,hi,ei,_⟩ := N.two r w x x hw
    obtain ⟨j,hj,ej,_⟩ := N.two r w t t hw
    have e := sameKey x t p i j hi hj ei ej
    dsimp only at e
    rw [collapsed x p t,ei,ej] at e
    exact e.symm.trans (collapsed x (pair (pair x t) r) r)
  exact pq ((gate p).symm.trans ((trivialT (pair p p) p).trans
      ((trivialT (pair p q) p).symm.trans (gate q))))

theorem prescribe (N : Names T pair D) (p q : X) (pq : p ≠ q)
    (gate : ∀ y, T (pair p y) p = y) (x : X) (g : X → X) (hg : D g) :
    ∃ b, 0 < b ∧ N.pt b = x ∧ ∀ y, N.F b y = g y := by
  obtain ⟨j,hj,ex⟩ := exception N p q pq gate
  obtain ⟨a,_,ea,fa⟩ := N.extendGraph j hj ex x g hg
  refine ⟨Points.ap a (Points.pr N.i j), Points.argPos _ (Points.prpos _ _),?_,?_⟩
  · rw [N.appPt,N.pairPt _ _ N.ip,ea]
  · intro y
    rw [N.comp _ _ (Points.prpos _ _), N.fork _ _ N.ip,N.ident,fa]

theorem uniform (N : Names T pair D) (p q : X) (pq : p ≠ q)
    (gate : ∀ y, T (pair p y) p = y) (f : X → X) (hf : D f) :
    ∃ d, Stores T D f d := by
  obtain ⟨c,hc,_,fc⟩ := prescribe N p q pq gate p f hf
  refine ⟨N.pt (Points.Q c),?_⟩
  intro t g hg
  obtain ⟨b,_,eb,fb⟩ := prescribe N p q pq gate t g hg
  refine ⟨_,⟨N.pt (Points.Q (Points.pr c b)),rfl⟩,?_⟩
  rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
  have e := N.row c b hc y
  dsimp only at e
  rw [eb,fc,fb] at e
  exact e

variable {f : X → X} {d k m a b p : X}

/-- Formula (3). A separate choice of constant action suffices for each value. -/
theorem move (st : Stores T D f d) (consts : ∀ z, D (fun _ => z))
    {v z : X} (hv : Total T d v) (hz : B T (f v) z) : C T d v z := by
  obtain ⟨t,ht⟩ := hv
  obtain ⟨y,rfl⟩ := hz
  obtain ⟨s,hs,law⟩ := st t _ (consts y)
  exact ⟨s,hs,law v ht⟩

theorem inhabited (T : X → X → X) (d : X) : ∃ v, Total T d v :=
  ⟨_,d,_,⟨d,rfl⟩,rfl⟩

theorem anchor (st : Stores T D f d) (consts : ∀ z, D (fun _ => z))
    (step : ∀ v, v ≠ k → B T (f v) k) (fa : f k = a) :
    ∀ z, B T a z → C T d k z := by
  have hk : Total T d k := by
    obtain ⟨v,hv⟩ := inhabited T d
    by_cases e : v = k
    · exact e ▸ hv
    · exact ⟨v,move st consts hv (step v e)⟩
  intro z hz
  exact move st consts hk (fa.symm ▸ hz)

/-- One range covers both coordinates with their choices independent. -/
theorem coordinates (st : Stores T D f d)
    (choose2 : ∀ x y : X, ∃ g, D g ∧ g k = x ∧ g m = y)
    {t : X} (hk : C T d t k) (hm : C T d t m)
    {x y : X} (hx : B T (f k) x) (hy : B T (f m) y) :
    ∃ s, B T d s ∧ T s k = x ∧ T s m = y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  obtain ⟨g,hg,eg,fg⟩ := choose2 u v
  obtain ⟨s,hs,e⟩ := st t g hg
  refine ⟨s,hs,?_,?_⟩
  · rw [e k hk,eg]
  · rw [e m hm,fg]

/-- The large-factor case of the product bound. Only one point outside
    the two triggers is needed in each factor. -/
theorem product (st : Stores T D f d) (consts : ∀ z, D (fun _ => z))
    (choose2 : ∀ x y : X, ∃ g, D g ∧ g k = x ∧ g m = y)
    (fa : f k = a) (fb : f m = b)
    (extraA : ∃ x, B T a x ∧ x ≠ k ∧ x ≠ m)
    (extraB : ∃ x, B T b x ∧ x ≠ k ∧ x ≠ m)
    (step : ∀ v, v ≠ k → v ≠ m → B T (f v) k ∧ B T (f v) m) :
    ∀ x y, B T a x → B T b y → ∃ s, B T d s ∧ T s k = x ∧ T s m = y := by
  obtain ⟨t,ht,tk,tm⟩ : ∃ t, Total T d t ∧ t ≠ k ∧ t ≠ m := by
    obtain ⟨v,hv⟩ := inhabited T d
    by_cases e : v = k
    · obtain ⟨x,hx,xk,xm⟩ := extraA
      have h : B T (f v) x := by rw [e,fa]; exact hx
      exact ⟨x,⟨v,move st consts hv h⟩,xk,xm⟩
    by_cases e' : v = m
    · obtain ⟨x,hx,xk,xm⟩ := extraB
      have h : B T (f v) x := by rw [e',fb]; exact hx
      exact ⟨x,⟨v,move st consts hv h⟩,xk,xm⟩
    exact ⟨v,hv,e,e'⟩
  have hk := move st consts ht (step t tk tm).1
  have hm := move st consts ht (step t tk tm).2
  intro x y hx hy
  exact coordinates st choose2 hk hm (fa.symm ▸ hx) (fb.symm ▸ hy)

/-- Each first coordinate survives deletion of an arbitrary single code. -/
theorem eraseOne (D0 A : X → Prop) (readX readY : X → X)
    (u v : X) (ne : u ≠ v)
    (cv : ∀ x, A x → ∀ y, y = u ∨ y = v →
      ∃ s, D0 s ∧ readX s = x ∧ readY s = y) (r : X) :
    ∀ x, A x → ∃ s, D0 s ∧ s ≠ r ∧ readX s = x := by
  intro x hx
  obtain ⟨s,hs,sx,sy⟩ := cv x hx u (.inl rfl)
  by_cases hr : s = r
  · obtain ⟨w,hw,wx,wy⟩ := cv x hx v (.inr rfl)
    exact ⟨w,hw,fun e => ne (sy.symm.trans ((congrArg readY (hr.trans e.symm)).trans wy)),wx⟩
  · exact ⟨s,hs,hr,sx⟩

theorem imageExcept (st : Stores T D f d) (consts : ∀ z, D (fun _ => z))
    (step : ∀ v, v ≠ k → B T (f v) k) (fa : f k = a)
    (h : X → X) (eqh : ∀ v, v ≠ k → T (f v) p = h v) :
    ∃ s, B T d s ∧ ∀ x, B T a x → x ≠ k → T s x = h x := by
  obtain ⟨s,hs,law⟩ := st k _ (consts p)
  exact ⟨s,hs,fun x hx hn => (law x (anchor st consts step fa x hx)).trans (eqh x hn)⟩

/-- All nonexceptional fibres are covered by one image of a product. -/
theorem collection (st : Stores T D f d) (consts : ∀ z, D (fun _ => z))
    (step : ∀ v, v ≠ k → B T (f v) k) (fa : f k = a) :
    ∀ x, B T a x → ∀ y, B T (f x) y →
      ∃ s v, B T d s ∧ B T a v ∧ T s v = y := by
  intro x hx y hy
  have ht : Total T d x := ⟨k,anchor st consts step fa x hx⟩
  obtain ⟨s,hs,w⟩ := move st consts ht hy
  exact ⟨s,x,hs,hx,w⟩

/-- Formula (4). The same d works for every admissible predicate. -/
theorem subset (st : Stores T D (fun _ => a) d) (consts : ∀ z, D (fun _ => z))
    (u w : X) (ne : T a u ≠ T a w) (Y : X → Prop)
    (test : ∃ g, D g ∧ ∀ x, (Y x → g x = u) ∧ (¬ Y x → g x = w)) :
    ∃ s, B T d s ∧ ∀ x, B T a x → (Y x ↔ T s x = T a u) := by
  obtain ⟨t,ht⟩ := inhabited T d
  obtain ⟨g,hg,h⟩ := test
  obtain ⟨s,hs,law⟩ := st t g hg
  refine ⟨s,hs,?_⟩
  intro x hx
  rw [law x (move st consts ht hx)]
  by_cases e : Y x
  · rw [(h x).1 e]
    exact ⟨fun _ => rfl,fun _ => e⟩
  · rw [(h x).2 e]
    exact ⟨fun hx => (e hx).elim,fun bad => (ne bad.symm).elim⟩

#print axioms uniform
#print axioms product
#print axioms eraseOne
#print axioms imageExcept
#print axioms collection
#print axioms subset
end Slice

/- Transfer out of the *actual* point algebra. Only the maps and pairing
   have to commute with the projection. In particular neither the new
   storage row nor any of its consequences are hypotheses here. -/
namespace Descend
open Points
variable {X : Type}

structure Image (X : Type) where
  proj : Point → X
  onto : ∀ x, ∃ u, proj u = x
  F : Nat → X → X
  pair : X → X → X
  acts : ∀ a u, F a (proj u) = proj (act a u)
  pairs : ∀ u v, pair (proj u) (proj v) = proj (Points.pair u v)

namespace Image
variable (A : Image X)
def name (a : Nat) := A.proj (pt a)
def T (x y : X) := A.F 0 (A.pair x y)
def L := A.F (H ident)
def Named (f : X → X) := ∃ c, 0 < c ∧ ∀ t, A.F c t = f t
def Edit := ∀ (a : Nat) (z w : X), ∃ b, 0 < b ∧ A.F b z = w ∧
  ∀ t, t ≠ z → A.F b t = A.F a t

theorem read (u v : Point) : A.T (A.proj u) (A.proj v) = A.proj (readT u v) := by
  unfold T readT
  rw [A.pairs,A.acts]
theorem gate (x y : X) : A.T (A.pair x y) x = y := by
  obtain ⟨u,rfl⟩ := A.onto x
  obtain ⟨v,rfl⟩ := A.onto y
  rw [A.pairs,A.read]
  exact congrArg A.proj (diagonal u v)
theorem fst (x y : X) : A.L (A.pair x y) = x := by
  obtain ⟨u,rfl⟩ := A.onto x
  obtain ⟨v,rfl⟩ := A.onto y
  unfold L
  rw [A.pairs,A.acts]
  exact congrArg A.proj (leftPair u v)
theorem identF (x : X) : A.F ident x = x := by
  obtain ⟨u,rfl⟩ := A.onto x
  rw [A.acts,identAction]
theorem compF (a : Nat) {c : Nat} (hc : 0 < c) (x : X) :
    A.F (ap a c) x = A.F a (A.F c x) := by
  obtain ⟨u,rfl⟩ := A.onto x
  rw [A.acts, A.acts c, A.acts, compAction _ hc]
theorem constF (x : X) : A.Named (fun _ => x) := by
  obtain ⟨u,rfl⟩ := A.onto x
  obtain ⟨c,hc,h⟩ := constantName u
  refine ⟨c,hc,?_⟩
  intro t
  obtain ⟨v,rfl⟩ := A.onto t
  rw [A.acts,h]

def names (edit : A.Edit) : Slice.Names A.T A.pair A.Named where
  pt := A.name
  F := A.F
  i := ident
  ip := identPos
  ident := A.identF
  appPt := by
    intro a b
    unfold name
    rw [A.acts, action]
  comp := fun a _ h => A.compF a h
  pairPt := by
    intro a b h
    unfold name
    rw [A.pairs, pairPoint h]
  fork := by
    intro a b h t
    obtain ⟨u,rfl⟩ := A.onto t
    rw [A.acts,A.acts a,A.acts b,A.pairs,forkAction h]
  pre := by
    intro a h t
    obtain ⟨u,rfl⟩ := A.onto t
    unfold name
    rw [A.acts,A.pairs,prefixAction h]
  row := by
    intro c b hc y
    obtain ⟨u,rfl⟩ := A.onto y
    dsimp only [name]
    simp only [A.read, A.acts]
    exact congrArg A.proj (storagePoint hc b u)
  two := by
    intro x y u v ne
    obtain ⟨a,_,ha⟩ := A.constF v
    obtain ⟨b,hb,e,h⟩ := edit a x u
    exact ⟨b,hb,e,(h y (Ne.symm ne)).trans (ha y)⟩
  extendGraph := by
    intro j _ ex x g hg
    obtain ⟨c,_,hc⟩ := hg
    let r := A.name ident
    obtain ⟨a,ha,e,h⟩ := edit (ap c (H ident)) (A.pair r (A.name j)) x
    refine ⟨a,ha,e,?_⟩
    intro y
    have neq : A.pair y (A.F j y) ≠ A.pair r (A.name j) := by
      intro eq
      have ey := congrArg A.L eq
      rw [A.fst,A.fst] at ey
      subst y
      exact ex (A.gate r _ |>.symm.trans ((congrArg (fun z => A.T z r) eq.symm).trans (A.gate r _)))
    rw [h _ neq, A.compF c (show 0 < H ident from apPos identPos 0), hc]
    exact congrArg g (A.fst _ _)

/-- A separating image of the literal quotient closed under single-point
    changes has uniform storage for every represented function. -/
theorem stores (edit : A.Edit) (sep : A.name 0 ≠ A.name 1)
    (f : X → X) (hf : A.Named f) : ∃ d, Slice.Stores A.T A.Named f d :=
  Slice.uniform (A.names edit) _ _ sep (A.gate _) f hf

#print axioms stores

def R (x : X) := A.T x (A.L x)
def gateD (x y v : X) := A.T (A.pair x v) y
def Off := ∀ x y : X, x ≠ y → ∀ a b, A.gateD x y a = A.gateD x y b

theorem snd (x y : X) : A.R (A.pair x y) = y := by
  unfold R
  rw [A.fst,A.gate]
theorem atomF (a : Nat) : A.Named (A.F a) := by
  refine ⟨ap a ident,argPos _ identPos,?_⟩
  intro x
  rw [A.compF a identPos,A.identF]
theorem namedId : A.Named (fun x => x) := ⟨ident,identPos,A.identF⟩
theorem compose {f g : X → X} (hf : A.Named f) (hg : A.Named g) :
    A.Named (fun x => f (g x)) := by
  obtain ⟨a,_,ha⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  refine ⟨ap a b,argPos _ hb,?_⟩
  intro x
  rw [A.compF a hb,ha,eb]
theorem pairF {f g : X → X} (hf : A.Named f) (hg : A.Named g) :
    A.Named (fun x => A.pair (f x) (g x)) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,_,eb⟩ := hg
  refine ⟨pr a b,prpos _ _,?_⟩
  intro x
  obtain ⟨u,rfl⟩ := A.onto x
  dsimp only
  rw [← ea,← eb,A.acts,A.acts a,A.acts b,A.pairs,forkAction ha]
theorem readF {f g : X → X} (hf : A.Named f) (hg : A.Named g) :
    A.Named (fun x => A.T (f x) (g x)) :=
  A.compose (A.atomF 0) (A.pairF hf hg)
theorem gateF {f g h : X → X} (hf : A.Named f) (hg : A.Named g) (hh : A.Named h) :
    A.Named (fun x => A.gateD (f x) (g x) (h x)) := A.readF (A.pairF hf hh) hg
theorem chooseF {f : X → X} (hf : A.Named f) :
    ∃ g, A.Named g ∧ ∀ y, (∃ x, f x = y) → f (g y) = y := by
  obtain ⟨a,_,ha⟩ := hf
  obtain ⟨b,_,hb⟩ := inverseOnRange a
  refine ⟨A.F b,A.atomF b,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨u,rfl⟩ := A.onto x
  rw [← ha,← ha,A.acts,A.acts,A.acts,hb]

/-- Two complementary gates encode a single change to a map. An inverse
    on the range then recovers the value selected by the open gate. -/
theorem editOfOff (off : A.Off) (p q : X) (pq : p ≠ q) : A.Edit := by
  intro a z w
  let D := fun x y => A.gateD x z y
  let N := fun x y => A.gateD (D x p) (D x q) y
  have diag (y : X) : D z y = y := A.gate z y
  have stop (y u : X) : N z y = N z u := by
    unfold N
    rw [diag,diag]
    exact off p q pq y u
  have go (x : X) (h : x ≠ z) (y : X) : N x y = y := by
    have e : D x p = D x q := off x z h p q
    unfold N
    rw [e]
    exact A.gate _ _
  have dF {f g} (hf : A.Named f) (hg : A.Named g) :
      A.Named (fun x => D (f x) (g x)) := A.gateF hf (A.constF z) hg
  have nF {f g} (hf : A.Named f) (hg : A.Named g) :
      A.Named (fun x => N (f x) (g x)) :=
    A.gateF (dF hf (A.constF p)) (dF hf (A.constF q)) hg
  have lf : A.Named A.L := A.atomF _
  have rf : A.Named A.R := A.readF A.namedId lf
  let h := fun t => A.pair (A.L t) (A.pair (D (A.L t) (A.R t)) (N (A.L t) (A.R t)))
  let request := fun x => A.pair x (A.pair (D x w) (N x (A.F a x)))
  have hn : A.Named h := A.pairF lf (A.pairF (dF lf rf) (nF lf rf))
  have rn : A.Named request := A.pairF A.namedId
      (A.pairF (dF A.namedId (A.constF w)) (nF A.namedId (A.atomF a)))
  obtain ⟨g,gn,gg⟩ := A.chooseF hn
  obtain ⟨b,hb,eb⟩ := A.compose rf (A.compose gn rn)
  have range (x : X) : h (g (request x)) = request x := by
    apply gg
    by_cases e : x = z
    · subst x
      refine ⟨A.pair z w,?_⟩
      unfold h request
      rw [A.fst,A.snd,stop w (A.F a z)]
    · refine ⟨A.pair x (A.F a x),?_⟩
      unfold h request
      have d : D x (A.F a x) = D x w := off x z e _ _
      rw [A.fst,A.snd,d]
  have both (x : X) :
      A.pair (D x (A.F b x)) (N x (A.F b x)) = A.pair (D x w) (N x (A.F a x)) := by
    have e := range x
    change A.pair _ _ = A.pair x _ at e
    have l := congrArg A.L e
    have r := congrArg A.R e
    rw [A.fst,A.fst] at l
    rw [A.snd,A.snd] at r
    rw [eb]
    rwa [l] at r
  refine ⟨b,hb,?_,?_⟩
  · have e := congrArg A.L (both z)
    rwa [A.fst,A.fst,diag,diag] at e
  · intro t ne
    have e := congrArg A.R (both t)
    rwa [A.snd,A.snd,go t ne,go t ne] at e

theorem uniformOfOff (off : A.Off) (sep : A.name 0 ≠ A.name 1)
    (f : X → X) (hf : A.Named f) : ∃ d, Slice.Stores A.T A.Named f d :=
  A.stores (A.editOfOff off _ _ sep) sep f hf

#print axioms uniformOfOff

/-- Every nontrivial congruence on the image is universal. -/
def Simple := ∀ (R : X → X → Prop), Equivalence R →
  (∀ a x y, R x y → R (A.F a x) (A.F a y)) →
  (∀ x y z w, R x y → R z w → R (A.pair x z) (A.pair y w)) →
  ∀ x y, x ≠ y → R x y → ∀ u v, R u v

theorem compatible (a : Nat) (x y : X) :
    A.gateD x y (A.F a x) = A.gateD x y (A.F a y) := by
  obtain ⟨u,rfl⟩ := A.onto x
  obtain ⟨v,rfl⟩ := A.onto y
  unfold gateD
  rw [A.acts,A.acts,A.pairs,A.pairs,A.read,A.read]
  exact congrArg A.proj (compatibility a u v)

theorem offOfSimple (simple : A.Simple) : A.Off := by
  intro x y ne u v
  let R := fun r s => ∀ a, A.gateD x y (A.F a r) = A.gateD x y (A.F a s)
  have eqv : Equivalence R :=
    ⟨fun _ _ => rfl,fun h a => (h a).symm,fun h j a => (h a).trans (j a)⟩
  have closed (f : X → X) (hf : A.Named f) (r s : X) (e : R r s) : R (f r) (f s) := by
    intro a
    obtain ⟨b,_,hb⟩ := A.compose (A.atomF a) hf
    have h := e b
    rw [hb,hb] at h
    exact h
  have unary := fun a => closed _ (A.atomF a)
  have binary (r s t w : X) (hr : R r s) (ht : R t w) :
      R (A.pair r t) (A.pair s w) :=
    eqv.trans (closed _ (A.pairF A.namedId (A.constF t)) r s hr)
      (closed _ (A.pairF (A.constF s) A.namedId) t w ht)
  have h := simple R eqv unary binary x y ne (fun a => A.compatible a x y) u v ident
  rw [A.identF,A.identF] at h
  exact h

/-- Uniformity on each slice, with the simple quotient as the only
    additional algebraic construction beyond the literal point quotient. -/
theorem uniformOfSimple (simple : A.Simple) (sep : A.name 0 ≠ A.name 1)
    (f : X → X) (hf : A.Named f) : ∃ d, Slice.Stores A.T A.Named f d :=
  A.uniformOfOff (A.offOfSimple simple) sep f hf

#print axioms uniformOfSimple
end Image
end Descend
