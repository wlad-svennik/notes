/-
  R. Gutin. From the checked numerical rows to the point interpretation.
  This file specializes to ZF147. The rules are written independently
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
def storage (a b c : Nat) := I (T (Q c) (pr a (T (Q (H c)) (Q b)))) (ap (ap 0 (pr c b)) (T (Q c) a))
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

theorem storagePoint (hc : 0 < c) (b : Nat) (t : Point) :
    let d := pt (Q c)
    let s := readT (pt (Q (H c))) (pt (Q b))
    let v := readT d t
    readT d (pair t s) = readT (act c v) (act b v) := by
  obtain ⟨a,ha,rfl⟩ := hasRep t
  dsimp only
  have hcq : 0 < Q c := prpos _ _
  have hhq : 0 < Q (H c) := prpos _ _
  have hbq : 0 < Q b := prpos _ _
  rw [readPoint hhq hbq,pairPoint ha,readPoint hcq (prpos _ _),readPoint hcq ha]
  unfold readT
  rw [← forkAction hc,← compAction _ (prpos _ _),action]
  exact same (row1 a b c hc) (apPos (argPos _ (prpos _ _)) _)

/-- Every represented action admits a reader closed under all outputs of each
    table it selects. This only uses the first quotient, before maximality. -/
theorem hull (a : Nat) :
    ∃ d e : Point,
      (∀ b : Nat, ∃ s u : Point, s = readT e u ∧
        ∀ t, readT d (pair t s) = readT (act a (readT d t)) (act b (readT d t))) ∧
      (∀ t z : Point, ∃ w, readT d w = readT (act a (readT d t)) z) := by
  obtain ⟨c,hc,eqc⟩ := positiveName a
  let d := pt (Q c)
  let e := pt (Q (H c))
  have store (b : Nat) (t : Point) :
      readT d (pair t (readT e (pt (Q b)))) =
         readT (act a (readT d t)) (act b (readT d t)) := by
    rw [← eqc]
    exact storagePoint hc b t
  refine ⟨d,e,fun b => ⟨_,pt (Q b),rfl,store b⟩,?_⟩
  intro t z
  obtain ⟨b,_,eqb⟩ := constantName z
  refine ⟨pair t (readT e (pt (Q b))),?_⟩
  rw [store,eqb]

/-- Abstract diagonal obstruction. The predicate involved is a single
    explicit first-order formula. We do not need a powerset axiom. -/
theorem diagonalObstruction {X : Type} (T P : X → X → X) (d m k : X) (ne : m ≠ k) :
    let R := fun t u => ∃ y, T d y = t ∧ T d (P y u) = m
    ¬ ∃ s v, T d v = s ∧ ∀ y,
      (¬ R (T d y) (T d y) → T d (P y s) = m) ∧
      (R (T d y) (T d y) → T d (P y s) = k) := by
  intro R bad
  obtain ⟨s,v,hv,code⟩ := bad
  have absent : ¬ R s s := by
    intro h
    obtain ⟨y,hy,he⟩ := h
    have matchY : R (T d y) (T d y) := by rw [hy]; exact ⟨y,hy,he⟩
    exact ne (he.symm.trans ((code y).2 matchY))
  exact absent ⟨v,hv,(code v).1 (by rw [hv]; exact absent)⟩

#print axioms hull
#print axioms diagonalObstruction

#print axioms literal_halts
#print axioms compatibility
#print axioms preimage
#print axioms leftPair
#print axioms rightName
#print axioms inverseOnRange
#print axioms storagePoint
end Points
