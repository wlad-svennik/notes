/-
  R. Gutin. From the checked numerical rows to the point interpretation.
  This file specializes to the PA program. The rules are written independently
  in the notation of the paper and checked by definitional equality.
-/
import Verify
namespace Points
open CountUp (I E)
open Gate42 (Generated)
set_option maxHeartbeats 2500000

def ap (f x : Nat) := I x f
def pr (x y : Nat) := E x y
def Q (x : Nat) := pr 0 x
def H (x : Nat) := ap x 0
def T (x y : Nat) := ap 0 (pr x y)
def D (x y t : Nat) := T (pr t x) y
def common (a b c : Nat) := E (I c a) (E (I b a) (I b c))
def storage (a _b c : Nat) := I (ap c (T c a)) (T (Q c) (T c a))
def off (a b c : Nat) := I (D b c (ap a b)) (D b c (ap a c))
def fork (a b c : Nat) := I (pr (ap c b) (ap a b)) (ap (pr c a) b)
def diag (a b c : Nat) := E (I b c) (I a (D b c a))
def comp (a b c : Nat) := I (ap (ap a c) b) (ap a (ap c b))
def inv (a b c : Nat) := I (ap c b) (ap (ap c (H c)) (pr a (ap c b)))
def suff (a b c : Nat) := E (I b c) (I (ap (Q c) a) (pr a b))
def body (a b c : Nat) := [inv a b c, comp a b c, diag a b c,
   fork a b c, off a b c, storage a b c, common a b c]

theorem asWritten (a b c : Nat) :
    Gate42.kept a b c = if a = 0 then body a b c else suff a b c :: body a b c := rfl

private theorem useRow {a b c n : Nat} (hc : 0 < c) (h : n ∈ body a b c) : Generated n := by
  apply Generated.row a b c n hc
  rw [asWritten]
  split
  · exact h
  · exact List.mem_cons_of_mem _ h

theorem row1 (a b c : Nat) (hc : 0 < c) : Generated (common a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row2 (a b c : Nat) (hc : 0 < c) : Generated (storage a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row3 (a b c : Nat) (hc : 0 < c) : Generated (off a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row4 (a b c : Nat) (hc : 0 < c) : Generated (fork a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row5 (a b c : Nat) (hc : 0 < c) : Generated (diag a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row6 (a b c : Nat) (hc : 0 < c) : Generated (comp a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row7 (a b c : Nat) (hc : 0 < c) : Generated (inv a b c) :=
  useRow (a:=a) (b:=b) hc (by simp [body])
theorem row8 (a b c : Nat) (hc : 0 < c) (ha : 0 < a) : Generated (suff a b c) := by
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

theorem join (hc : 0 < c) (_ha : 0 < a)
    (l : Related c a) (r : Related b a) : Related b c :=
  Generated.det (Generated.det (row1 a b c hc) l) r

theorem gate (a : Nat) (h : Related b c) (hc : 0 < c) : Related a (D b c a) :=
  Generated.det (row5 a b c hc) h

theorem suffixRule (ha : 0 < a) (h : Related b c) (hc : 0 < c) :
    Related (ap (Q c) a) (pr a b) := Generated.det (row8 a b c hc ha) h

theorem reflPos (hx : 0 < x) : Related x x := by
  have s : Related (ap 1 1) (ap (ap 1 (H 1)) (pr 1 (ap 1 1))) := row7 1 1 1 (by decide)
  have t := join (by decide) (by decide) s s
  have u := gate x t (by decide)
  exact join hx (dpos _ _ _) u u

theorem symmPos (hx : 0 < x) (hy : 0 < y) (h : Related x y) : Related y x :=
  join hx hy h (reflPos hy)
theorem transPos (hy : 0 < y) (hc : 0 < c) (h : Related x y) (g : Related y c) :
    Related x c := join hc hy (symmPos hy hc g) h

theorem app (a : Nat) (h : Related b c) (hc : 0 < c) : Related (ap a b) (ap a c) := by
  have u : Related (D b c (ap a c)) (D b c (ap a b)) := symmPos (dpos _ _ _) (dpos _ _ _) (row3 a b c hc)
  exact join (argPos a hc) (dpos _ _ _) (gate _ h hc)
    (join (dpos _ _ _) (dpos _ _ _) u (gate _ h hc))

theorem pairSecond (ha : 0 < a) (h : Related b c) (hc : 0 < c) :
    Related (pr a b) (pr a c) := by
  have hp : 0 < ap (Q c) a := apPos (prpos _ _) _
  exact transPos hp (prpos _ _) (symmPos hp (prpos _ _) (suffixRule ha h hc))
    (suffixRule ha (reflPos hc) hc)

theorem pairFirst (h : Related b c) (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) :
    Related (pr b a) (pr c a) := by
  have u := suffixRule hb (reflPos ha) ha
  have v := suffixRule hc (reflPos ha) ha
  have hp : 0 < ap (Q a) b := apPos (prpos _ _) _
  have ht : 0 < ap (Q a) c := apPos (prpos _ _) _
  exact transPos hp (prpos _ _) (symmPos hp (prpos _ _) u)
    (transPos ht (prpos _ _) (app (Q a) h hc) v)

def z := D 1 1 0
theorem zp : 0 < z := dpos _ _ _
theorem zero : Related 0 z := gate 0 (reflPos (by decide : 0 < 1)) (by decide)
/-- Twice applying a suffix, then reading the result, represents identity
    on positive inputs. This also compares every positive shadow of zero. -/
def pin (x : Nat) := ap 0 (ap (Q 1) (ap (Q 1) x))
theorem pinPos (x : Nat) : 0 < pin x := argPos _ (apPos (prpos _ _) _)
theorem pinId (hx : 0 < x) : Related (pin x) x := by
  have ho : 0 < 1 := by decide
  have hx1 := suffixRule hx (reflPos ho) ho
  have hx2 := app (Q 1) hx1 (prpos _ _)
  have hx3 := suffixRule (prpos x 1) (reflPos ho) ho
  have h : Related (pin x) (D 1 1 x) := app 0
    (transPos (apPos (prpos _ _) _) (prpos _ _) hx2 hx3) (prpos _ _)
  exact join hx (dpos _ _ _) (gate x (reflPos ho) ho) h

theorem pinZero (h : Related 0 x) (hx : 0 < x) : Related (pin 0) x := by
  have u : Related (pin 0) (pin x) := app 0
    (app (Q 1) (app (Q 1) h hx) (apPos (prpos _ _) _)) (apPos (prpos _ _) _)
  exact transPos (pinPos x) hx u (pinId hx)

theorem uniqueZero (h : Related 0 x) (hx : 0 < x) : Related z x :=
  transPos (pinPos 0) hx (symmPos (pinPos 0) zp (pinZero zero zp)) (pinZero h hx)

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
    exact same (app f h (repPos j)) (argPos f (repPos j)))

theorem action (f n : Nat) : act f (pt n) = pt (ap f n) :=
  Eq.symm (same (app f (repRel n) (repPos n)) (argPos f (repPos n)))

def pair (x y : Point) : Point :=
  Quotient.liftOn₂ x y (fun m n => pt (pr (rep m) (rep n))) (by
    intro i j k l h g
    exact Eq.trans (same (pairFirst h (repPos i) (repPos k) (repPos j)) (prpos _ _))
      (same (pairSecond (repPos k) g (repPos l)) (prpos _ _)))

theorem pairPoint (hx : 0 < x) (y : Nat) : pair (pt x) (pt y) = pt (pr x y) := by
  change pt (pr (rep x) (rep y)) = pt (pr x y)
  rw [repEq hx]
  exact Eq.symm (same (pairSecond hx (repRel y) (repPos y)) (prpos _ _))

def readT (x y : Point) := act 0 (pair x y)
def gateD (x y t : Point) := readT (pair t x) y

theorem readPoint {x : Nat} (hx : 0 < x) (y : Nat) :
    readT (pt x) (pt y) = pt (T x y) := by
  unfold readT
  rw [pairPoint hx y, action]
  rfl

theorem DPoint (b c : Nat) (ha : 0 < a) :
    gateD (pt b) (pt c) (pt a) = pt (D b c a) := by
  unfold gateD
  rw [pairPoint ha, readPoint (prpos _ _)]
  rfl

theorem hasRep (x : Point) : ∃ n : Nat, 0 < n ∧ x = pt n := by
  refine Quotient.inductionOn x ?_
  intro n
  exact ⟨rep n,repPos n,same (repRel n) (repPos n)⟩

theorem diagonal (x t : Point) : gateD x x t = t := by
  obtain ⟨n,hn,rfl⟩ := hasRep x
  obtain ⟨m,hm,rfl⟩ := hasRep t
  rw [DPoint n n hm]
  exact Eq.symm (same (gate m (reflPos hn) hn) (dpos _ _ _))

theorem compatibility (a : Nat) (x y : Point) :
    gateD x y (act a x) = gateD x y (act a y) := by
  obtain ⟨b,hb,rfl⟩ := hasRep x
  obtain ⟨c,hc,rfl⟩ := hasRep y
  rw [action,action,DPoint b c (argPos a hb),DPoint b c (argPos a hc)]
  exact same (row3 a b c hc) (dpos _ _ _)

theorem suffixAction (hc : 0 < c) (t : Point) :
    act (Q c) t = pair t (pt c) := by
  obtain ⟨a,ha,rfl⟩ := hasRep t
  rw [action,pairPoint ha]
  exact same (suffixRule ha (reflPos hc) hc) (prpos _ _)

theorem forkAction (hc : 0 < c) (a : Nat) (t : Point) :
    act (pr c a) t = pair (act c t) (act a t) := by
  obtain ⟨b,_,rfl⟩ := hasRep t
  rw [action,action,action,pairPoint (apPos hc _)]
  exact Eq.symm (same (row4 a b c hc) (apPos (prpos _ _) _))

theorem compAction (a : Nat) (hc : 0 < c) (t : Point) :
    act (ap a c) t = act a (act c t) := by
  obtain ⟨b,_,rfl⟩ := hasRep t
  rw [action,action,action]
  exact same (row6 a b c hc) (argPos a (apPos hc _))

theorem preimage (hc : 0 < c) (t y : Point) :
    act c (act (H c) (pair y (act c t))) = act c t := by
  obtain ⟨b,_,rfl⟩ := hasRep t
  obtain ⟨a,ha,rfl⟩ := hasRep y
  rw [H, ← compAction c (apPos hc 0), action, pairPoint ha, action]
  exact Eq.symm (same (row7 a b c hc) (apPos (apPos hc _) _))

theorem suffixInjective (x u v : Point) (h : pair u x = pair v x) : u = v := by
  calc u = readT (pair u x) x := (diagonal x u).symm
       _ = readT (pair v x) x := by rw [h]
       _ = v := diagonal x v

def ident := ap (H (Q 1)) (pr (Q 1) (Q 1))
theorem identPos : 0 < ident := argPos _ (prpos _ _)
theorem identAction (t : Point) : act ident t = t := by
  have hj : 0 < Q 1 := prpos _ _
  have h := preimage hj t (act (Q 1) t)
  unfold ident
  rw [compAction _ (prpos _ _), forkAction hj]
  apply suffixInjective (pt 1)
  rw [← suffixAction (by decide : 0 < 1), ← suffixAction (by decide : 0 < 1)]
  exact h

def right (x : Point) := act (H ident) x
def left (x : Point) := readT x (right x)
theorem rightPair (x y : Point) : right (pair x y) = y := by
  have h := preimage identPos y x
  simp only [identAction] at h
  exact h
theorem leftPair (x y : Point) : left (pair x y) = x := by
  unfold left
  rw [rightPair]
  exact diagonal y x

theorem positiveName (a : Nat) : ∃ c, 0 < c ∧ ∀ t, act c t = act a t := by
  refine ⟨ap a ident, argPos _ identPos, ?_⟩
  intro t
  rw [compAction _ identPos,identAction]

theorem constantName (x : Point) : ∃ c, 0 < c ∧ ∀ t, act c t = x := by
  obtain ⟨a,ha,rfl⟩ := hasRep x
  refine ⟨ap (H ident) (Q a), argPos _ (prpos _ _), ?_⟩
  intro t
  rw [compAction _ (show 0 < Q a from prpos _ _),suffixAction ha]
  exact rightPair _ _

theorem leftName : ∃ c, 0 < c ∧ ∀ t, act c t = left t := by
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

theorem storagePoint (hc : 0 < c) (t : Point) :
    readT (pt (Q c)) (readT (pt c) t) = act c (readT (pt c) t) := by
  obtain ⟨a,_,rfl⟩ := hasRep t
  rw [readPoint hc a,action, readPoint (show 0 < Q c from prpos _ _)]
  exact Eq.symm (same (row2 a 0 c hc) (tpos _ _))

theorem storageZero (hc : 0 < c) : readT (pt (Q c)) (pt c) = pt 0 := by
  rw [readPoint (show 0 < Q c from prpos _ _)]
  exact Eq.symm (same (gate 0 (reflPos hc) hc) (dpos _ _ _))

def InRange (d t : Point) := ∃ x, readT d x = t
theorem rangeGrowth (hc : 0 < c) :
    InRange (pt (Q c)) (pt 0) ∧
    ∀ t, InRange (pt c) t → InRange (pt (Q c)) (act c t) := by
  refine ⟨⟨pt c,storageZero hc⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨_,storagePoint hc x⟩

#print axioms asWritten
#print axioms rangeGrowth
#print axioms literal_halts
#print axioms compatibility
#print axioms preimage
#print axioms leftPair
#print axioms leftName
#print axioms inverseOnRange
#print axioms storagePoint

/- The labelled-range construction. "NamedAt" is only required for the
   individual functions used below. The maximal-congruence argument that
   supplies those names in the further quotient is in PA 3 and PA 4. -/
namespace Labels

def NamedAt (d : Point) (f : Point → Point) :=
  ∃ c, 0 < c ∧ pt c = d ∧ ∀ x, act c x = f x

theorem reader {d : Point} {f : Point → Point} (hf : NamedAt d f) :
    ∃ e, readT e d = pt 0 ∧ ∀ t, InRange d t → readT e t = f t := by
  obtain ⟨c,hc,rfl,h⟩ := hf
  refine ⟨pt (Q c),storageZero hc,?_⟩
  rintro _ ⟨x,rfl⟩
  rw [storagePoint hc,h]

variable (J : Point → Point)
def elem (d h y : Point) := ∃ t, InRange d t ∧ readT h t = J y

theorem empty (avoid : ∀ t, pt 0 ≠ J t) {d : Point}
    (zeroLabel : NamedAt d (fun _ => pt 0)) :
    ∃ h, ∀ y, ¬elem J d h y := by
  obtain ⟨h,_,he⟩ := reader zeroLabel
  refine ⟨h,?_⟩
  rintro y ⟨t,ht,hty⟩
  exact avoid y ((he t ht).symm.trans hty)

open Classical in
noncomputable def keep (h : Point) (P : Point → Prop) (t : Point) :=
  if ∃ y, readT h t = J y ∧ P y then readT h t else pt 0

theorem separate (inj : ∀ x y, J x = J y → x = y) (avoid : ∀ t, pt 0 ≠ J t)
    (d h : Point) (P : Point → Prop) (name : NamedAt d (keep J h P)) :
    ∃ k, ∀ y, elem J d k y ↔ elem J d h y ∧ P y := by
  obtain ⟨k,_,he⟩ := reader name
  refine ⟨k,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,eq⟩
    rw [he t ht] at eq
    unfold keep at eq
    split at eq
    · rename_i ok
      obtain ⟨x,ex,px⟩ := ok
      exact ⟨⟨t,ht,eq⟩,inj x y (ex.symm.trans eq) ▸ px⟩
    · exact False.elim (avoid y eq)
  · rintro ⟨⟨t,ht,eq⟩,py⟩
    refine ⟨t,ht,?_⟩
    rw [he t ht]
    unfold keep
    rw [ite_eq_left (show ∃ x, readT h t = J x ∧ P x from ⟨y,eq,py⟩),eq]

open Classical in
noncomputable def moveLabels (L : Point → Point) (d h y t : Point) :=
  if t = pt 0 then J y
  else if J (L t) = t ∧ InRange d (L t) then readT h (L t) else pt 0

theorem adjoin (L : Point → Point) (undo : ∀ t, L (J t) = t)
    (avoid : ∀ t, pt 0 ≠ J t) (d h y : Point) (grow : NamedAt d J)
    (labels : ∀ e, NamedAt e (moveLabels J L d h y)) :
    ∃ e k, ∀ x, elem J e k x ↔ elem J d h x ∨ x = y := by
  obtain ⟨e,ep,he⟩ := reader grow
  obtain ⟨k,_,hk⟩ := reader (labels e)
  refine ⟨e,k,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨t,ht,eq⟩
    rw [hk t ht] at eq
    unfold moveLabels at eq
    split at eq
    · right
      exact (undo x).symm.trans ((congrArg L eq.symm).trans (undo y))
    · split at eq
      · rename_i ok
        exact Or.inl ⟨L t,ok.2,eq⟩
      · exact False.elim (avoid x eq)
  · rintro (⟨t,ht,hx⟩ | rfl)
    · have ht' : InRange e (J t) := ⟨t,he t ht⟩
      refine ⟨J t,ht',?_⟩
      rw [hk _ ht']
      unfold moveLabels
      rw [ite_eq_right (Ne.symm (avoid t)),undo t,ite_eq_left (And.intro rfl ht),hx]
    · have hp : InRange e (pt 0) := ⟨d,ep⟩
      refine ⟨pt 0,hp,?_⟩
      rw [hk _ hp]
      unfold moveLabels
      rw [ite_eq_left rfl]

#print axioms empty
#print axioms separate
#print axioms adjoin
end Labels
end Points

/- The reachability argument of PA 5. Only intersections with the
   particular predicate P are required for its induction instance. -/
namespace LocalReach

variable {A : Type} (coded : (A → Prop) → Prop) (F : A → A)
def reaches (a b : A) := ∃ X, coded X ∧ X a ∧ X b ∧
  ∀ Y, coded Y → (∀ x, Y x → X x) → Y a → (∀ x, Y x → X (F x) → Y (F x)) → Y b

theorem start (a : A) (single : coded (fun x => x = a)) : reaches coded F a a :=
  ⟨_,single,rfl,rfl,fun _ _ _ ha _ => ha⟩

theorem step
    (intersection : ∀ X Y, coded X → coded Y → coded (fun x => X x ∧ Y x))
    (insert : ∀ X y, coded X → coded (fun x => X x ∨ x = y))
    (a b : A) (h : reaches coded F a b) : reaches coded F a (F b) := by
  obtain ⟨X,hx,ha,_,minX⟩ := h
  refine ⟨_,insert X (F b) hx,Or.inl ha,Or.inr rfl,?_⟩
  intro Y hy _ hya closed
  have both := minX _ (intersection X Y hx hy) (fun x h => h.1) ⟨ha,hya⟩
    (fun x h hf => ⟨hf,closed x h.2 (Or.inl hf)⟩)
  exact closed b both.2 (Or.inr rfl)

theorem inductionOn (P : A → Prop)
    (separate : ∀ X, coded X → coded (fun x => X x ∧ P x))
    (a b : A) (ha : P a) (closed : ∀ x, P x → P (F x))
    (h : reaches coded F a b) : P b := by
  obtain ⟨X,hx,hxa,_,minX⟩ := h
  exact (minX _ (separate X hx) (fun x h => h.1) ⟨hxa,ha⟩
    (fun x h hf => ⟨hf,closed x h.2⟩)).2

#print axioms step
#print axioms inductionOn
end LocalReach
