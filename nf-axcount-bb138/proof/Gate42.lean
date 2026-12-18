import Weak143
namespace Gate42
open CountUp (I E Letter stack inst F)
open Weak (Raw finite)
open Loose (Model real reject bigl bigr termB Pos sig)
open Tiny (ev atom arrow)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def wL : List Letter := [.z,.c,.s,.i,.b,.s,.a,.z,.i,.b,.s,.b,.s,.s,.s,.z,.c,.z,.c,.s,.i,.b,.s,.a,.s,.i,.s,.s,.i,.b,.z,.c,.s,.i,.b,.s,.a,.s,.i,.s,.s,.a,.c,.s,.s,.s]
def rL (a b c : Nat) := (I (I (I (E 0 c) b) (I a (I (I 1 b) b))) (I (I (E 0 (I c (E (I (E 0 c) b) a))) (I b (E (I (E 0 c) b) a))) (I a c)))
def wF : List Letter := [.a,.b,.s,.a,.c,.s,.b,.c,.s,.s,.s,.i]
def rF (a b c : Nat) := (E (I a b) (I (I a c) (I b c)))
def wK : List Letter := [.z,.z,.c,.s,.i,.s,.a,.s,.c,.s]
def rK (a _b c : Nat) := (I (I (I 0 (E 0 c)) a) c)
def wD : List Letter := [.b,.c,.s,.z,.c,.s,.i,.b,.s,.a,.s,.a,.s,.s,.i]
def rD (a b c : Nat) := (E (I b c) (I (I (I (E 0 c) b) a) a))
def wG : List Letter := [.z,.i,.i,.b,.s,.a,.s,.c,.s,.b,.z,.c,.s,.i,.s,.a,.c,.s,.s,.s]
def rG (a b c : Nat) := (I (I (I (I (I 0 1) b) a) c) (I (I b (E 0 c)) (I a c)))
def wX : List Letter := [.a,.b,.s,.a,.c,.s,.b,.c,.s,.s,.i,.s,.i]
def rX (a b c : Nat) := (E (I a b) (E (I a c) (I b c)))
def shift := 1
def once (x : Nat) := I shift x
def twice (x : Nat) := I shift (once x)
def rStep (_a b c : Nat) := I (I (twice b) c) (once b)
def wStep : List Letter := [.z,.i,.z,.i,.b,.s,.s,.c,.s,.z,.i,.b,.s,.s]
def word := wL ++ wF ++ wK ++ wD ++ wG ++ wX ++ wStep
def chunk (a b c : Nat) := [rX a b c,rG a b c,rD a b c,rK a b c,rF a b c,rL a b c]
theorem len : word.length = 130 := by decide
theorem literal (a b c t stk q) :
 word.foldl (inst a c) ⟨t,stack stk,b,q⟩ =
 ⟨rStep a b c,stack (chunk a b c ++ t::stk),b,q⟩ := by
 simp only [word,wStep,wK,wF,wD,wX,wG,wL,List.foldl_append,List.foldl_cons,List.foldl_nil,
   inst,F.push,CountUp.unpair_pair,chunk,rK,rF,rD,rX,rG,rL,rStep,twice,once,shift,Fresh.tag,Fresh.wh]
 rfl
theorem dropped (b c) : c ≠ E (rStep 0 b c) b :=
 Loose.compare _ _ _ (bigl _ _ _ (bigr _ _ _ (Nat.le_refl _)))
def kept (a b c : Nat) :=
 if a=0 then chunk a b c else rStep a b c :: chunk a b c
inductive Generated : Nat → Prop
| zero : Generated 0
| row (a b c n) (p : 0<c) (q : n ∈ kept a b c) : Generated n
| det {u v} : Generated (E u v) → Generated u → Generated v
/-!
The witness E(I(E(0,c),b),a) stores the context a in its final component.
Its first component is positive, so it cannot be a tester tag. The inverse
translation reads c and b from that first component alone.
-/
open Cascade (fst snd smaller unI unE)

def oddTerm (x y : Nat) : Nat :=
 if x = 0 then E 0 y
 else E (snd (fst x)) (snd x)

def recode (n : Nat) : Nat :=
 if _p : 0<n then
   if n%2=0 then I (recode (fst n)) (recode (snd n))
   else oddTerm (recode (fst n)) (recode (snd n))
 else 0
termination_by n
decreasing_by all_goals first | exact (smaller n _p).1 | exact (smaller n _p).2

theorem recode_zero : recode 0 = 0 := by rw [recode];rfl

theorem recode_I (x y) :
    recode (I x y) = I (recode x) (recode y) := by
 have ⟨p,q,e⟩ := unI x y
 by_cases z : I x y = 0
 · have g := CountUp.le_left x y
   have f := CountUp.le_right x y
   obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
   simp only [show I 0 0=0 by rfl,recode_zero]
 · rw [recode,dite_eq_left (by omega),ite_eq_left e,p,q]

theorem recode_E (x y) :
    recode (E x y) = oddTerm (recode x) (recode y) := by
 have ⟨p,q,e⟩ := unE x y
 rw [recode,dite_eq_left (by unfold E;omega),ite_eq_right (by omega),p,q]

theorem recode_pos (n) (p : 0<n) : 0 < recode n := by
 rw [recode,dite_eq_left p]
 split
 · by_cases a : 0<fst n
   · exact Nat.zero_lt_of_lt (Tiny.left _ (recode_pos _ a))
   by_cases b : 0<snd n
   · exact Nat.zero_lt_of_lt (Tiny.right _ (recode_pos _ b))
   have eq : CountUp.pair (snd n) (fst n) = n/2 := CountUp.pair_unpair _
   rw [Nat.eq_zero_of_not_pos a,Nat.eq_zero_of_not_pos b] at eq
   change 0 = n/2 at eq
   omega
 · unfold oddTerm
   split
   all_goals exact Nat.succ_pos _
termination_by n
decreasing_by all_goals first | exact (smaller n p).1 | exact (smaller n p).2

theorem recode_tag (x) : recode (E 0 x) = E 0 (recode x) := by
 rw [recode_E,recode_zero,oddTerm,ite_eq_left rfl]

theorem recode_one : recode 1 = 1 := by
 change recode (E 0 0) = E 0 0
 rw [recode_tag,recode_zero]

theorem backward (x y u) :
 recode (E (I (E 0 x) y) u) = E (recode x) (recode y) := by
 have pos : 0<I (E 0 x) y := Nat.zero_lt_of_lt (Tiny.left _ (Nat.succ_pos _))
 rw [recode_E,oddTerm,ite_eq_right (Nat.ne_of_gt (recode_pos _ pos)),
    recode_I,recode_tag,(unI _ _).1,(unI _ _).2.1,(unE _ _).2.1]

def rel (x y) := Generated (I x y)
theorem get (a b c n) (p : 0<c) (q : n ∈ chunk a b c) : Generated n := by
 apply Generated.row a b c _ p
 unfold kept
 split
 · exact q
 · exact List.mem_cons_of_mem _ q
/-- Direct calculation on the raw relation before passing to Weak.Raw. -/
theorem common {x y z} (h : rel x y) (k : rel x z) (p : 0<z) : rel y z :=
 Generated.det (Generated.det (get x y z (rX x y z) p (by simp [chunk])) h) k

theorem diag139 {b c} (h : rel b c) (pc : 0<c) (a) :
    rel (I (Fresh.tst c b) a) a :=
 Generated.det (get a b c (rD a b c) pc (by simp [chunk])) h

theorem appl139 {b c} (h : rel b c) {u} (pu : 0<u) : rel (I b u) (I c u) :=
 Generated.det (get b c u (rF b c u) pu (by simp [chunk])) h

theorem refl139 {x : Nat} (px : 0<x) : rel x x := by
 have k : rel (I (Fresh.constF 1) 1) 1 := get 1 0 1 (rK 1 0 1) (Nat.succ_pos _) (by simp [chunk])
 have h := diag139 (common k k (Nat.succ_pos _)) (Nat.succ_pos _) x
 exact common h h px

theorem sym139 {x y} (h : rel x y) (px : 0<x) : rel y x :=
 common h (refl139 px) px

theorem cat139 {x y z} (h : rel x y) (g : rel y z) (px : 0<x) (pz : 0<z) :
    rel x z :=
 common (sym139 h px) g pz

def dbl (b : Nat) := I (once b) b
def witness139 (a b c : Nat) := E (Fresh.tst c b) a

/-- Remove both diagonal testers. Only function congruence has been used. -/
theorem fused {b c} (h : rel b c) (pc : 0<c) (a) : rel (I a (dbl b)) (I a c) := by
 let w := witness139 a b c
 have pw : 0<w := Nat.succ_pos _
 have l : rel (I (Fresh.tst c b) (I a (dbl b)))
     (I (Fresh.tst (I c w) (I b w)) (I a c)) :=
   get a b c (rL a b c) pc (by simp [chunk])
 have ht := diag139 h pc (I a (dbl b))
 have hd := diag139 (appl139 h pw) (Nat.zero_lt_of_lt (Tiny.right c pw)) (I a c)
 have pt : 0<I (Fresh.tst (I c w) (I b w)) (I a c) :=
   Nat.zero_lt_of_lt (Tiny.right _ (Nat.zero_lt_of_lt (Tiny.right _ pc)))
 have po : 0<once b := Nat.zero_lt_of_lt (Tiny.left _ (show 0<1 from Nat.succ_pos _))
 have pd : 0<dbl b := Nat.zero_lt_of_lt (Tiny.left _ po)
 exact cat139 (common ht l pt) hd (Nat.zero_lt_of_lt (Tiny.right _ pd))
      (Nat.zero_lt_of_lt (Tiny.right _ pc))

theorem arg139 {b c} (h : rel b c) (pb : 0<b) (pc : 0<c) (a) :
    rel (I a b) (I a c) :=
 common (fused (refl139 pb) pb a) (fused h pc a) (Nat.zero_lt_of_lt (Tiny.right a pc))

theorem hitrow (b) (pb : 0<b) : rel (I (once b) b) b := by
 have h : rel 1 1 := refl139 (Nat.succ_pos _)
 have k := fused (refl139 pb) pb (Fresh.tst 1 1)
 have p : 0<I (Fresh.tst 1 1) b := Nat.zero_lt_of_lt (Tiny.right _ pb)
 have q : 0<dbl b := Nat.zero_lt_of_lt (Tiny.right _ pb)
 exact cat139 (common (diag139 h (Nat.succ_pos _) (dbl b)) k p)
    (diag139 h (Nat.succ_pos _) b) q pb

theorem plain (a b c) (pb : 0<b) (pc : 0<c) :
 rel (I (Fresh.tst c b) (I a b))
     (I (Fresh.tst (I c (witness139 a b c)) (I b (witness139 a b c))) (I a c)) := by
 have q : 0<dbl b := Nat.zero_lt_of_lt (Tiny.right _ pb)
 have h := arg139 (hitrow b pb) q pb a
 have k := arg139 h (Nat.zero_lt_of_lt (Tiny.right _ q))
                    (Nat.zero_lt_of_lt (Tiny.right _ pb)) (Fresh.tst c b)
 exact common k (get a b c (rL a b c) pc (by simp [chunk]))
    (Nat.zero_lt_of_lt (Tiny.right _ (Nat.zero_lt_of_lt (Tiny.right _ pc))))

theorem rows : Raw rel := by
 constructor
 · intro x u p q
   exact Or.inl (get u 0 x (rK u 0 x) p (by simp [chunk]))
 · intro x y u p q t
   refine ⟨E (I (E 0 x) y) u,Nat.succ_pos _,?_⟩
   exact Or.inr (Or.inl (plain u y x q p))
 · intro x d e p q
   exact Or.inr (get e d x (rG e d x) p (by simp [chunk]))
 · intro x y u p q f g
   exact Generated.det (get u y x (rD u y x) p (by simp [chunk])) f
 · intro x y u _ q f _
   exact Or.inl (Generated.det (get x y u (rF x y u) q (by simp [chunk])) f)
 · intro x y u p q f g
   exact common g f q
def interpreted (r : Nat → Nat → Prop) (x y : Nat) :=
 r (recode x) (recode y)

theorem translated {r} (v : Model r)
 (step : ∀ b c, r (I (twice b) c) (once b))
 (hit : ∀ t a b, r (I t (I a (I (once b) b))) (I t (I a b)))
 {z} (p : Generated z) : ev (interpreted r) z := by
 induction p with
 | zero => exact (atom _ 0 0).mpr (v.refl _)
 | det _ _ f h => exact Tiny.mp _ f h
 | row a b c n p q =>
   have pc := recode_pos _ p
   have inner (z) (g : z ∈ chunk a b c) : ev (interpreted r) z := by
     simp only [chunk,List.mem_cons,List.not_mem_nil,or_false] at g
     rcases g with (rfl|rfl|rfl|rfl|rfl|rfl)
     · simp only [rX,arrow,atom,interpreted]
       have t := Tiny.right b p
       exact ⟨Tiny.gt _ t,fun g => ⟨t,fun f => v.cat (v.sym g) f⟩⟩
     · simp only [rG,atom,interpreted,recode_I,recode_tag,recode_one,recode_zero]
       exact v.sym (v.g _ _ _ pc)
     · simp only [rD,arrow,atom,interpreted,recode_I,recode_tag]
       exact ⟨Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left b (show 0<Fresh.tag c from Nat.succ_pos _))))),fun f => v.d _ _ _ pc f⟩
     · simp only [rK,atom,interpreted,recode_I,recode_tag,recode_zero]
       exact v.konst _ _ pc
     · simp only [rF,arrow,atom,interpreted,recode_I]
       refine ⟨Tiny.left _ (Nat.zero_lt_of_lt (Tiny.right a p)),?_⟩
       intro f
       by_cases pa : 0<recode a
       · exact v.sym (v.f _ _ _ pa (v.sym f))
       by_cases pb : 0<recode b
       · exact v.f _ _ _ pb f
       rw [Nat.eq_zero_of_not_pos pa,Nat.eq_zero_of_not_pos pb]
       exact v.refl _
     · simp only [rL,atom,interpreted,recode_I,recode_tag,recode_one,backward c b a]
       exact v.cat (hit _ _ _) (v.other _ _ _ pc)
   unfold kept at q
   split at q
   · exact inner _ q
   · rcases List.mem_cons.mp q with h|h
     · subst n
       simp only [rStep,twice,once,shift,atom,interpreted,recode_I,recode_one]
       exact step _ _
     · exact inner _ h

theorem valid {r} (v : Model r)
 (step : ∀ b c, r (I (twice b) c) (once b))
 (hit : ∀ t a b, r (I t (I a (I (once b) b))) (I t (I a b)))
 (p : Generated 2) : ev r 2 := by
 have h := (atom (interpreted r) 0 1).mp (translated v step hit p)
 unfold interpreted at h
 rw [recode_zero,recode_one] at h
 exact (atom r 0 1).mpr h

theorem complete (no : ¬Generated 2) (l : List (Pos × Pos)) :
 ∃ U, Rising.Cong sig U ∧ Rising.Laws sig U ∧
  ¬U (Rising.eye sig) (Rising.K sig (Rising.eye sig)) ∧
  ∀ a ∈ l, Rising.Split sig U a.1 a.2 :=
 finite rows no l

theorem steprow (b c : Nat) (pc : 0<c) :
    rel (I (twice b) c) (once b) :=
 Generated.row 1 b c (rStep 1 b c) pc (by simp [kept])
#print axioms hitrow
#print axioms rows
#print axioms valid
#print axioms literal
#print axioms complete
end Gate42
