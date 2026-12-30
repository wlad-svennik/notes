import Verify
import Alg
/- From the checked numerical rows of the seven-row machine to the point
   interpretation. The rules are written independently in the notation of
   the paper and checked by definitional equality. -/
namespace Points
open CountUp (I E)
open Gate42 (Generated)
set_option maxHeartbeats 2500000

def ap (f x : Nat) := I x f
def pr (x y : Nat) := E x y
def Q (x : Nat) := pr 0 x
def H (x : Nat) := ap x 0
def T (w y : Nat) := ap 0 (pr w y)
def D (x y t : Nat) := T (pr x t) y
def R (a : Nat) := ap a (ap (H a) a)
def storage (_a b c : Nat) := I (ap c (T (Q c) b)) (T (Q c) (T (Q c) b))
def off (a b c : Nat) := I (D c b (ap (R a) c)) (D c b (ap a b))
def fork (a b c : Nat) := I (pr (ap c b) (ap a b)) (ap (pr c a) b)
def comp (a b c : Nat) := I (ap (ap a c) b) (ap a (ap c b))
def diag (a b c : Nat) := E (I b c) (I a (D c b a))
def pref (a b c : Nat) := E (I b c) (I (ap (Q c) a) (pr a b))
def common (a b c : Nat) := E (I b c) (E (I a c) (I b a))
def body (a b c : Nat) := [fork a b c, comp a b c, common a b c, storage a b c,
  diag a b c, off a b c]

theorem asWritten (a b c : Nat) :
    Gate42.kept a b c = if a = 0 then body a b c else pref a b c :: body a b c := rfl

private theorem useRow {a b c n : Nat} (hc : 0 < c) (h : n ∈ body a b c) : Generated n := by
  apply Generated.row a b c n hc
  rw [asWritten]
  split
  · exact h
  · exact List.mem_cons_of_mem _ h

variable {a b c x y : Nat}
theorem rowStorage (a b c : Nat) (hc : 0 < c) : Generated (storage a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem rowOff (a b c : Nat) (hc : 0 < c) : Generated (off a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem rowFork (a b c : Nat) (hc : 0 < c) : Generated (fork a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem rowComp (a b c : Nat) (hc : 0 < c) : Generated (comp a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem rowDiag (a b c : Nat) (hc : 0 < c) : Generated (diag a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem rowCommon (a b c : Nat) (hc : 0 < c) : Generated (common a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem rowPref (a b c : Nat) (hc : 0 < c) (ha : 0 < a) : Generated (pref a b c) := by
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

/-- Two names related to a common positive name are related. -/
theorem join (hc : 0 < c) (l : Related b c) (r : Related a c) : Related b a :=
  Generated.det (Generated.det (rowCommon a b c hc) l) r
theorem gate (a : Nat) (h : Related b c) (hc : 0 < c) : Related a (D c b a) :=
  Generated.det (rowDiag a b c hc) h
theorem pre (h : Related b c) (hc : 0 < c) (ha : 0 < a) :
    Related (ap (Q c) a) (pr a b) := Generated.det (rowPref a b c hc ha) h

theorem reflPos (hx : 0 < x) : Related x x := by
  have s : Related (ap (ap 1 1) 1) (ap 1 (ap 1 1)) := rowComp 1 1 1 (by decide)
  have hu : 0 < ap 1 (ap 1 1) := argPos _ (by decide)
  have t : Related (ap (ap 1 1) 1) (ap (ap 1 1) 1) := join hu s s
  have u := gate x t (argPos _ (by decide))
  exact join (dpos _ _ _) u u
theorem symmPos (hx : 0 < x) (hy : 0 < y) (h : Related x y) : Related y x :=
  join hy (reflPos hy) h
theorem transPos (hy : 0 < y) (hc : 0 < c) (h : Related x y) (g : Related y c) :
    Related x c := join hy h (symmPos hy hc g)

/-- The collapsed action `R f` agrees with `f` across a proved equality. -/
theorem collapse (f : Nat) (hb : 0 < b) (hc : 0 < c) (h : Related b c) :
    Related (ap f b) (ap (R f) c) := by
  have u : Related (D c b (ap f b)) (D c b (ap (R f) c)) := by
    have v : Related (D c b (ap (R f) c)) (D c b (ap f b)) := rowOff f b c hc
    exact symmPos (dpos _ _ _) (dpos _ _ _) v
  exact transPos (dpos _ _ _) (argPos _ hc) (transPos (dpos _ _ _) (dpos _ _ _) (gate _ h hc) u)
    (symmPos (argPos _ hc) (dpos _ _ _) (gate _ h hc))
theorem app (f : Nat) (hb : 0 < b) (hc : 0 < c) (h : Related b c) :
    Related (ap f b) (ap f c) :=
  join (argPos _ hc) (collapse f hb hc h) (collapse f hc hc (reflPos hc))

theorem pairSecond (ha : 0 < a) (hc : 0 < c) (h : Related b c) :
    Related (pr a b) (pr a c) := by
  have hp : 0 < ap (Q c) a := apPos (prpos _ _) _
  exact transPos hp (prpos _ _) (symmPos hp (prpos _ _) (pre h hc ha)) (pre (reflPos hc) hc ha)
theorem pairFirst (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : Related b c) :
    Related (pr b a) (pr c a) := by
  have u := pre (reflPos ha) ha hb
  have v := pre (reflPos ha) ha hc
  have pu : 0 < ap (Q a) b := apPos (prpos _ _) _
  have pv : 0 < ap (Q a) c := apPos (prpos _ _) _
  exact transPos pu (prpos _ _) (symmPos pu (prpos _ _) u)
    (transPos pv (prpos _ _) (app (Q a) hb hc h) v)

def z := D 1 1 0
theorem zp : 0 < z := dpos _ _ _
theorem zero : Related 0 z := gate 0 (reflPos (by decide : 0 < 1)) (by decide)
theorem uniqueZero (h : Related 0 x) (hx : 0 < x) : Related z x := by
  have u : Related z (D 1 1 x) :=
    app 0 (prpos _ _) (prpos _ _)
      (pairFirst (by decide : 0 < 1) (prpos _ _) (prpos _ _) (pairSecond (by decide) hx h))
  exact join (dpos _ _ _) u (gate x (reflPos (by decide : 0 < 1)) (by decide))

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
    exact same (app f (repPos i) (repPos j) h) (argPos f (repPos j)))
theorem action (f : Nat) {n : Nat} (hn : 0 < n) : act f (pt n) = pt (ap f n) := by
  change pt (ap f (rep n)) = _
  rw [repEq hn]
def pair (x y : Point) : Point :=
  Quotient.liftOn₂ x y (fun m n => pt (pr (rep m) (rep n))) (by
    intro i j k l h g
    exact Eq.trans (same (pairFirst (repPos j) (repPos i) (repPos k) h) (prpos _ _))
      (same (pairSecond (repPos k) (repPos l) g) (prpos _ _)))
theorem pairPoint (hx : 0 < x) (hy : 0 < y) : pair (pt x) (pt y) = pt (pr x y) := by
  change pt (pr (rep x) (rep y)) = pt (pr x y)
  rw [repEq hx,repEq hy]
theorem hasRep (x : Point) : ∃ n : Nat, 0 < n ∧ pt n = x := by
  refine Quotient.inductionOn x ?_
  intro n
  exact ⟨rep n,repPos n,Eq.symm (same (repRel n) (repPos n))⟩

def cell (x t : Point) := pair x t
theorem readPoint {w y : Nat} (hw : 0 < w) (hy : 0 < y) :
    act 0 (cell (pt w) (pt y)) = pt (T w y) := by
  rw [cell,pairPoint hw hy,action 0 (prpos _ _)]
  rfl
theorem DPoint {t : Nat} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    act 0 (cell (cell (pt x) (pt t)) (pt y)) = pt (D x y t) := by
  rw [show cell (pt x) (pt t) = pt (pr x t) from pairPoint hx ht,readPoint (prpos _ _) hy]
  rfl
theorem compAction (a : Nat) (hc : 0 < c) (t : Point) :
    act (ap a c) t = act a (act c t) := by
  obtain ⟨b,hb,rfl⟩ := hasRep t
  rw [action _ hb,action _ hb,action _ (argPos _ hb)]
  exact same (rowComp a b c hc) (argPos a (argPos c hb))
theorem forkAction (hc : 0 < c) (a : Nat) (t : Point) :
    act (pr c a) t = pair (act c t) (act a t) := by
  obtain ⟨b,hb,rfl⟩ := hasRep t
  rw [action _ hb,action _ hb,action _ hb,pairPoint (argPos _ hb) (argPos _ hb)]
  exact Eq.symm (same (rowFork a b c hc) (argPos _ hb))
theorem suffixAction (hc : 0 < c) (t : Point) :
    act (Q c) t = pair t (pt c) := by
  obtain ⟨b,hb,rfl⟩ := hasRep t
  rw [action _ hb,pairPoint hb hc]
  exact same (pre (reflPos hc) hc hb) (prpos _ _)

def algebra : Seven.Alg Point where
  pt := pt
  act := act
  cell := cell
  ap := ap
  code := pr
  Q := Q
  H := H
  onto := hasRep
  appos := fun a _ h => argPos a h
  codepos := fun _ _ => prpos _ _
  Qpos := fun _ => prpos _ _
  Hpos := fun _ h => apPos h 0
  appPt := fun a _ h => (action a h).symm
  comp := fun a _ h y => compAction a h y
  codePt := fun _ _ ha hb => (pairPoint ha hb).symm
  codeF := fun _ b ha _ y => forkAction ha b y
  pre := fun _ h y => suffixAction h y
  gate := by
    intro x t
    obtain ⟨n,hn,rfl⟩ := hasRep x
    obtain ⟨m,hm,rfl⟩ := hasRep t
    rw [DPoint hn hn hm]
    exact Eq.symm (same (gate m (reflPos hn) hn) (dpos _ _ _))
  compat := by
    intro a x y
    obtain ⟨c,hc,rfl⟩ := hasRep x
    obtain ⟨b,hb,rfl⟩ := hasRep y
    have e : pt (D c b (ap a b)) = pt (D c b (ap a c)) := by
      rw [← same (rowOff a b c hc) (dpos _ _ _),← DPoint hc hb (argPos _ hc),
        ← same (collapse a hc hc (reflPos hc)) (argPos _ hc),DPoint hc hb (argPos _ hc)]
    rw [action _ hc,action _ hb,DPoint hc hb (argPos _ hc),DPoint hc hb (argPos _ hb),e]
  norm := by
    intro a ha t
    obtain ⟨b,hb,rfl⟩ := hasRep t
    rw [show H a = ap a 0 from rfl,← compAction (ap a 0) ha,← compAction a (apPos (apPos ha 0) a),action _ hb,action _ hb]
    exact Eq.symm (same (collapse a hb hb (reflPos hb)) (argPos _ hb))

/-- The storage row on points. -/
theorem storageAction : ∀ c, 0 < c → ∀ y,
    algebra.rd (algebra.pt (algebra.Q c)) (algebra.rd (algebra.pt (algebra.Q c)) y) =
      algebra.act c (algebra.rd (algebra.pt (algebra.Q c)) y) := by
  intro c hc y
  obtain ⟨b,hb,rfl⟩ := hasRep y
  change act 0 (cell (pt (Q c)) (act 0 (cell (pt (Q c)) (pt b)))) = act c (act 0 (cell (pt (Q c)) (pt b)))
  rw [readPoint (w:=Q c) (prpos _ _) hb,readPoint (w:=Q c) (prpos _ _) (tpos _ _),action _ (tpos _ _)]
  exact Eq.symm (same (rowStorage 0 b c hc) (tpos _ _))

#print axioms literal_halts
#print axioms algebra
end Points
