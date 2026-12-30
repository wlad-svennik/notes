import Weak143
namespace Gate42
open CountUp (I E Letter stack inst F)
open Weak (Raw finite)
open Loose (Model real reject bigl bigr termB Pos sig)
open Tiny (ev atom arrow)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def wL : List Letter := [.z,.c,.b,.c,.s,.b,.c,.s,.s,.i,.s,.s,.i,.b,.b,.c,.s,.b,.c,.s,.s,.i,.s,.s,.a,.b,.s,.s,.z,.c,.s,.i,.b,.s,.a,.c,.s,.s,.s]
def rL (a b c : Nat) := (I (I (I (E 0 (I c (E (I b c) (I b c)))) (I b (E (I b c) (I b c)))) (I a b)) (I (I (E 0 c) b) (I a c)))
def wF : List Letter := [.a,.b,.s,.a,.c,.s,.b,.c,.s,.s,.s,.i]
def rF (a b c : Nat) := (E (I a b) (I (I a c) (I b c)))
def wK : List Letter := [.z,.z,.c,.s,.i,.s,.a,.s,.c,.s]
def rK (a _b c : Nat) := (I (I (I 0 (E 0 c)) a) c)
def wD : List Letter := [.b,.c,.s,.z,.c,.s,.i,.b,.s,.a,.s,.a,.s,.s,.i]
def rD (a b c : Nat) := (E (I b c) (I (I (I (E 0 c) b) a) a))
def wG : List Letter := [.z,.i,.b,.s,.a,.s,.c,.s,.b,.z,.c,.s,.i,.s,.a,.c,.s,.s,.s]
def rG (a b c : Nat) := (I (I (I (I 1 b) a) c) (I (I b (E 0 c)) (I a c)))
def wX : List Letter := [.a,.b,.s,.a,.c,.s,.b,.c,.s,.s,.i,.s,.i]
def rX (a b c : Nat) := (E (I a b) (E (I a c) (I b c)))
def word := wL ++ wF ++ wK ++ wD ++ wG ++ wX
def chunk (a b c : Nat) := [rG a b c,rD a b c,rK a b c,rF a b c,rL a b c]
theorem len : word.length = 108 := by decide
theorem literal (a b c t stk q) :
 word.foldl (inst a c) ⟨t,stack stk,b,q⟩ =
 ⟨rX a b c,stack (chunk a b c ++ t::stk),b,q⟩ := by
 simp only [word,wK,wF,wD,wX,wG,wL,List.foldl_append,List.foldl_cons,List.foldl_nil,
   inst,F.push,CountUp.unpair_pair,chunk,rK,rF,rD,rX,rG,rL]
 rfl
theorem dropped (b c) : c ≠ E (rX 0 b c) b :=
 Loose.compare _ _ _ (termB _ _ _ (bigr _ _ _ (termB _ _ _ (bigl _ _ _ (bigr _ _ _ (Nat.le_refl _))))))
def kept (a b c : Nat) :=
 if a=0 then chunk a b c else rX a b c :: chunk a b c
inductive Generated : Nat → Prop
| zero : Generated 0
| row (a b c n) (p : 0<c) (q : n ∈ kept a b c) : Generated n
| det {u v} : Generated (E u v) → Generated u → Generated v
/-!
The new witness has two equal components. Both are the pair of the
two arguments in reverse order. Tags still have first component 0,
whereas the new witness has positive first component whenever c > 0.
-/
open Cascade (fst snd smaller unI unE)

def oddTerm (back : Bool) (x y : Nat) : Nat :=
 if x = 0 then E 0 y
 else if back then E (snd x) (fst x) else E (I y x) (I y x)

def recode (back : Bool) (n : Nat) : Nat :=
 if _p : 0<n then
   if n%2=0 then I (recode back (fst n)) (recode back (snd n))
   else oddTerm back (recode back (fst n)) (recode back (snd n))
 else 0
termination_by n
decreasing_by all_goals first | exact (smaller n _p).1 | exact (smaller n _p).2

theorem recode_zero (back) : recode back 0 = 0 := by rw [recode];rfl

theorem recode_I (back x y) :
    recode back (I x y) = I (recode back x) (recode back y) := by
 have ⟨p,q,e⟩ := unI x y
 by_cases z : I x y = 0
 · have g := CountUp.le_left x y
   have f := CountUp.le_right x y
   obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
   simp only [show I 0 0=0 by rfl,recode_zero]
 · rw [recode,dite_eq_left (by omega),ite_eq_left e,p,q]

theorem recode_E (back x y) :
    recode back (E x y) = oddTerm back (recode back x) (recode back y) := by
 have ⟨p,q,e⟩ := unE x y
 rw [recode,dite_eq_left (by unfold E;omega),ite_eq_right (by omega),p,q]

theorem recode_pos (back n) (p : 0<n) : 0 < recode back n := by
 rw [recode,dite_eq_left p]
 split
 · by_cases a : 0<fst n
   · exact Nat.zero_lt_of_lt (Tiny.left _ (recode_pos back _ a))
   by_cases b : 0<snd n
   · exact Nat.zero_lt_of_lt (Tiny.right _ (recode_pos back _ b))
   have eq : CountUp.pair (snd n) (fst n) = n/2 := CountUp.pair_unpair _
   rw [Nat.eq_zero_of_not_pos a,Nat.eq_zero_of_not_pos b] at eq
   change 0 = n/2 at eq
   omega
 · unfold oddTerm
   split <;> try split
   all_goals exact Nat.succ_pos _
termination_by n
decreasing_by all_goals first | exact (smaller n p).1 | exact (smaller n p).2

theorem recode_tag (back x) : recode back (E 0 x) = E 0 (recode back x) := by
 rw [recode_E,recode_zero,oddTerm,ite_eq_left rfl]

theorem recode_one (back) : recode back 1 = 1 := by
 change recode back (E 0 0) = E 0 0
 rw [recode_tag,recode_zero]

def encode (n : Nat) := if n ≤ 1 then n else recode false n
theorem encoded (n) : encode n = recode false n := by
 unfold encode
 split
 · rename_i h
   rcases (show n=0 ∨ n=1 from by omega) with rfl|rfl
   · exact (recode_zero _).symm
   · exact (recode_one _).symm
 · rfl

theorem forward (x y) (p : 0<x) :
 recode false (E x y) = E (I (recode false y) (recode false x)) (I (recode false y) (recode false x)) := by
 rw [recode_E,oddTerm,ite_eq_right (Nat.ne_of_gt (recode_pos _ _ p))]
 rfl

theorem backward (x y) (p : 0<x) :
 recode true (E (I y x) (I y x)) = E (recode true x) (recode true y) := by
 rw [recode_E,oddTerm,ite_eq_right (Nat.ne_of_gt (recode_pos _ _ (Nat.zero_lt_of_lt (Tiny.right y p)))),
    recode_I,(unI _ _).1,(unI _ _).2.1]
 rfl

def rel (x y) := Generated (I (encode x) (encode y))
theorem get (a b c n) (p : 0<c) (q : n ∈ chunk a b c) : Generated n := by
 apply Generated.row a b c _ p
 unfold kept
 split
 · exact q
 · exact List.mem_cons_of_mem _ q
theorem rows : Raw rel := by
 constructor
 · intro x u p q
   simp only [Loose.edge,rel,Fresh.constF,Fresh.tag,Fresh.wh,encoded,recode_I,recode_tag,recode_zero]
   exact Or.inl (get (recode false u) 0 (recode false x) (rK (recode false u) 0 (recode false x)) (recode_pos _ _ p) (by simp [chunk]))
 · intro x y u p q t
   simp only [Loose.fork,Loose.edge,rel,Fresh.tst,Fresh.deep,Fresh.tag,Fresh.wh,
     encoded,recode_I,recode_tag,forward x y p]
   exact Or.inl (Or.inr (get (recode false u) (recode false y) (recode false x) (rL (recode false u) (recode false y) (recode false x))
     (recode_pos _ _ p) (by simp [chunk])))
 · intro x d e p q
   simp only [Loose.edge,rel,Fresh.tag,Fresh.wh,encoded,recode_I,recode_tag,recode_one]
   exact Or.inr (get (recode false e) (recode false d) (recode false x) (rG (recode false e) (recode false d) (recode false x))
     (recode_pos _ _ p) (by simp [chunk]))
 · intro x y u p q f g
   simp only [rel,Fresh.tst,Fresh.tag,Fresh.wh,encoded,recode_I,recode_tag] at f ⊢
   exact Generated.det (get (recode false u) (recode false y) (recode false x)
     (rD (recode false u) (recode false y) (recode false x)) (recode_pos _ _ p) (by simp [chunk])) f
 · intro x y u _ q f _
   simp only [Loose.edge,rel,encoded,recode_I] at f ⊢
   exact Or.inl (Generated.det (get (recode false x) (recode false y) (recode false u)
     (rF (recode false x) (recode false y) (recode false u)) (recode_pos _ _ q) (by simp [chunk])) f)
 · intro x y u p q f g
   simp only [rel,encoded] at f g ⊢
   exact Generated.det (Generated.det (Generated.row (recode false x) (recode false y) (recode false u)
      (rX (recode false x) (recode false y) (recode false u)) (recode_pos _ _ q)
      (by simp [kept,Nat.ne_of_gt (recode_pos false _ p)])) g) f
def interpreted (r : Nat → Nat → Prop) (x y : Nat) :=
 r (recode true x) (recode true y)

theorem translated {r} (v : Model r) {z} (p : Generated z) : ev (interpreted r) z := by
 induction p with
 | zero => exact (atom _ 0 0).mpr (v.refl _)
 | det _ _ f h => exact Tiny.mp _ f h
 | row a b c n p q =>
   have pc := recode_pos true _ p
   have inner (z) (g : z ∈ chunk a b c) : ev (interpreted r) z := by
     simp only [chunk,List.mem_cons,List.not_mem_nil,or_false] at g
     rcases g with (rfl|rfl|rfl|rfl|rfl)
     · simp only [rG,atom,interpreted,recode_I,recode_tag,recode_one]
       exact v.sym (v.g _ _ _ pc)
     · simp only [rD,arrow,atom,interpreted,recode_I,recode_tag]
       exact ⟨Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left b (show 0<Fresh.tag c from Nat.succ_pos _))))),fun f => v.d _ _ _ pc f⟩
     · simp only [rK,atom,interpreted,recode_I,recode_tag,recode_zero]
       exact v.konst _ _ pc
     · simp only [rF,arrow,atom,interpreted,recode_I]
       refine ⟨Tiny.left _ (Nat.zero_lt_of_lt (Tiny.right a p)),?_⟩
       intro f
       by_cases pa : 0<recode true a
       · exact v.sym (v.f _ _ _ pa (v.sym f))
       by_cases pb : 0<recode true b
       · exact v.f _ _ _ pb f
       rw [Nat.eq_zero_of_not_pos pa,Nat.eq_zero_of_not_pos pb]
       exact v.refl _
     · simp only [rL,atom,interpreted,recode_I,recode_tag,backward c b p]
       exact v.sym (v.l _ _ _ pc)
   unfold kept at q
   split at q
   · exact inner _ q
   · rcases List.mem_cons.mp q with h|h
     · subst n
       simp only [rX,arrow,atom,interpreted]
       have t := Tiny.right b p
       exact ⟨Tiny.gt _ t,fun g => ⟨t,fun f => v.cat (v.sym g) f⟩⟩
     · exact inner _ h

theorem valid {r} (v : Model r) (p : Generated 2) : ev r 2 := by
 have h := (atom (interpreted r) 0 1).mp (translated v p)
 unfold interpreted at h
 rw [recode_zero,recode_one] at h
 exact (atom r 0 1).mpr h

theorem complete (no : ¬Generated 2) (l : List (Pos × Pos)) :
 ∃ U, Rising.Cong sig U ∧ Rising.Laws sig U ∧
  ¬U (Rising.eye sig) (Rising.K sig (Rising.eye sig)) ∧
  ∀ a ∈ l, Rising.Split sig U a.1 a.2 :=
 finite rows no l

#print axioms rows
#print axioms valid
#print axioms literal
#print axioms complete
end Gate42
