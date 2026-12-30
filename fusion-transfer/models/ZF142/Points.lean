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
def Q (x : Nat) := pr x 0
def H (x : Nat) := ap x 0
def T (w y : Nat) := ap 0 (pr y w)
def D (x y t : Nat) := T (pr t x) y
def R (a : Nat) := ap (ap a (H a)) a
def storage (a b c : Nat) :=
  let d := Q c
  let s := T d (Q (pr b c))
  let v := T (T d a) b
  I (ap (ap 0 (pr b c)) v) (T s v)
def off (a b c : Nat) := I (D c b (ap a c)) (D c b (ap (R a) b))
def fork (a b c : Nat) := I (ap (pr a c) b) (pr (ap a b) (ap c b))
def comp (a b c : Nat) := I (ap (ap a c) b) (ap a (ap c b))
def diag (a b c : Nat) := E (I b c) (I a (D c b a))
def pref (a b c : Nat) := E (I b c) (I (ap (Q c) a) (pr b a))
def common (a b c : Nat) := E (I c a) (E (I b a) (I b c))
def body (a b c : Nat) := [storage a b c, off a b c, common a b c, comp a b c,
  diag a b c, fork a b c]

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

theorem join (hc : 0 < c) (_ha : 0 < a)
    (l : Related c a) (r : Related b a) : Related b c :=
  Generated.det (Generated.det (rowCommon a b c hc) l) r
theorem gate (a : Nat) (h : Related b c) (hc : 0 < c) : Related a (D c b a) :=
  Generated.det (rowDiag a b c hc) h
theorem pre (h : Related b c) (hc : 0 < c) (ha : 0 < a) :
    Related (ap (Q c) a) (pr b a) := Generated.det (rowPref a b c hc ha) h

theorem reflPos (hx : 0 < x) : Related x x := by
  have s : Related (ap (ap 1 1) 1) (ap 1 (ap 1 1)) := rowComp 1 1 1 (by decide)
  have hu : 0 < ap (ap 1 1) 1 := argPos _ (by decide)
  have t : Related (ap (ap 1 1) 1) (ap (ap 1 1) 1) := join hu (argPos _ (argPos _ (by decide))) s s
  have u := gate x t hu
  exact join hx (dpos _ _ _) u u
theorem symmPos (hx : 0 < x) (hy : 0 < y) (h : Related x y) : Related y x :=
  join hx hy h (reflPos hy)
theorem transPos (hy : 0 < y) (hc : 0 < c) (h : Related x y) (g : Related y c) :
    Related x c := join hc hy (symmPos hy hc g) h

/-- The collapsed action `R f` agrees with `f` across a proved equality. -/
theorem collapse (f : Nat) (hb : 0 < b) (hc : 0 < c) (h : Related b c) :
    Related (ap f c) (ap (R f) b) := by
  have u : Related (D c b (ap f c)) (D c b (ap (R f) b)) := rowOff f b c hc
  exact join (argPos _ hb) (dpos _ _ _)
    (transPos (dpos _ _ _) (dpos _ _ _) (gate _ h hc) (symmPos (dpos _ _ _) (dpos _ _ _) u)) (gate _ h hc)
theorem app (f : Nat) (hb : 0 < b) (hc : 0 < c) (h : Related b c) :
    Related (ap f b) (ap f c) :=
  join (argPos _ hc) (argPos _ hb) (collapse f hb hc h) (collapse f hb hb (reflPos hb))

theorem pairFirst (h : Related b c) (hc : 0 < c) (ha : 0 < a) :
    Related (pr b a) (pr c a) := by
  have hp : 0 < ap (Q c) a := apPos (prpos _ _) _
  exact transPos hp (prpos _ _) (symmPos hp (prpos _ _) (pre h hc ha)) (pre (reflPos hc) hc ha)
theorem pairSecond (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : Related b c) :
    Related (pr a b) (pr a c) := by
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
      (pairSecond (by decide : 0 < 1) (prpos _ _) (prpos _ _) (pairFirst h hx (by decide)))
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
    exact Eq.trans (same (pairFirst h (repPos k) (repPos j)) (prpos _ _))
      (same (pairSecond (repPos k) (repPos j) (repPos l) g) (prpos _ _)))
theorem pairPoint (hx : 0 < x) (hy : 0 < y) : pair (pt x) (pt y) = pt (pr x y) := by
  change pt (pr (rep x) (rep y)) = pt (pr x y)
  rw [repEq hx,repEq hy]
theorem hasRep (x : Point) : ∃ n : Nat, 0 < n ∧ pt n = x := by
  refine Quotient.inductionOn x ?_
  intro n
  exact ⟨rep n,repPos n,Eq.symm (same (repRel n) (repPos n))⟩

def cell (x t : Point) := pair t x
theorem readPoint {w y : Nat} (hw : 0 < w) (hy : 0 < y) :
    act 0 (cell (pt w) (pt y)) = pt (T w y) := by
  rw [cell,pairPoint hy hw,action 0 (prpos _ _)]
  rfl
theorem DPoint {t : Nat} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    act 0 (cell (cell (pt x) (pt t)) (pt y)) = pt (D x y t) := by
  rw [show cell (pt x) (pt t) = pt (pr t x) from pairPoint ht hx,readPoint (prpos _ _) hy]
  rfl
theorem compAction (a : Nat) (hc : 0 < c) (t : Point) :
    act (ap a c) t = act a (act c t) := by
  obtain ⟨b,hb,rfl⟩ := hasRep t
  rw [action _ hb,action _ hb,action _ (argPos _ hb)]
  exact same (rowComp a b c hc) (argPos a (argPos c hb))
theorem forkAction (hc : 0 < c) (a : Nat) (t : Point) :
    act (pr a c) t = pair (act a t) (act c t) := by
  obtain ⟨b,hb,rfl⟩ := hasRep t
  rw [action _ hb,action _ hb,action _ hb,pairPoint (argPos _ hb) (argPos _ hb)]
  exact same (rowFork a b c hc) (prpos _ _)
theorem prefixAction (hc : 0 < c) (t : Point) :
    act (Q c) t = pair (pt c) t := by
  obtain ⟨b,hb,rfl⟩ := hasRep t
  rw [action _ hb,pairPoint hc hb]
  exact same (pre (reflPos hc) hc hb) (prpos _ _)

def algebra : Seven.Alg Point where
  pt := pt
  act := act
  cell := cell
  ap := ap
  code := fun a b => pr b a
  Q := Q
  H := H
  key := fun c b => pr b c
  onto := hasRep
  appos := fun a _ h => argPos a h
  codepos := fun _ _ => prpos _ _
  Qpos := fun _ => prpos _ _
  Hpos := fun _ h => apPos h 0
  keypos := fun _ _ _ _ => prpos _ _
  appPt := fun a _ h => (action a h).symm
  comp := fun a _ h y => compAction a h y
  codePt := fun _ _ ha hb => (pairPoint hb ha).symm
  codeF := fun _ b ha _ y => forkAction ha b y
  pre := fun _ h y => prefixAction h y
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
    rw [action _ hc,action _ hb,DPoint hc hb (argPos _ hc),DPoint hc hb (argPos _ hb),
      same (rowOff a b c hc) (dpos _ _ _),← DPoint hc hb (argPos _ hb),
      ← same (collapse a hb hb (reflPos hb)) (argPos _ hb),DPoint hc hb (argPos _ hb)]
  norm := by
    intro a ha t
    obtain ⟨b,hb,rfl⟩ := hasRep t
    rw [show H a = ap a 0 from rfl,← compAction a (apPos ha 0),← compAction _ ha,action _ hb,action _ hb]
    exact Eq.symm (same (collapse a hb hb (reflPos hb)) (argPos _ hb))
  keyPt := by
    refine .inr ?_
    intro R _ h c b d hc hb hd e
    have t := h (Q b) _ _ e
    rw [prefixAction hb,prefixAction hb,pairPoint hb hc,pairPoint hb hd] at t
    exact t
  row := by
    intro c b hc hb t
    obtain ⟨a,ha,rfl⟩ := hasRep t
    dsimp only
    rw [readPoint (w:=Q c) (prpos _ _) ha,readPoint (tpos _ _) hb,readPoint (w:=Q c) (prpos _ _) (y:=Q (pr b c)) (prpos _ _),
      readPoint (tpos _ _) (tpos _ _)]
    rw [show cell (act c (pt (T (T (Q c) a) b))) (act b (pt (T (T (Q c) a) b))) =
      act (pr b c) (pt (T (T (Q c) a) b)) from (forkAction hc b _).symm,
      ← compAction 0 (prpos _ _),action _ (tpos _ _)]
    exact Eq.symm (same (rowStorage a b c hc) (tpos _ _))

#print axioms literal_halts
#print axioms algebra
end Points
