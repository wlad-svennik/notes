import LooseRaw
namespace Gate45
open CountUp (I E Letter stack inst F)
open Loose (Raw Model finite real reject bigl bigr termB Pos sig)
open Tiny (ev atom arrow)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def wF : List Letter := [.c,.b,.s,.c,.a,.s,.b,.a,.s,.s,.s,.i]
def rF (a b c : Nat) := (E (I c b) (I (I c a) (I b a)))
def wD : List Letter := [.a,.c,.s,.z,.c,.s,.i,.a,.s,.b,.s,.b,.s,.s,.i]
def rD (a b c : Nat) := (E (I a c) (I (I (I (E 0 c) a) b) b))
def wG : List Letter := [.a,.z,.c,.s,.i,.s,.b,.c,.s,.s,.z,.i,.a,.s,.b,.s,.c,.s,.s]
def rG (a b c : Nat) := (I (I (I a (E 0 c)) (I b c)) (I (I (I 1 a) b) c))
def wK : List Letter := [.z,.z,.c,.s,.i,.s,.a,.s,.c,.s]
def rK (a _b c : Nat) := (I (I (I 0 (E 0 c)) a) c)
def wL : List Letter := [.z,.c,.s,.i,.a,.s,.b,.c,.s,.s,.z,.c,.c,.a,.s,.i,.s,.s,.i,.a,.c,.a,.s,.i,.s,.s,.b,.a,.s,.s,.s]
def rL (a b c : Nat) := (I (I (I (E 0 c) a) (I b c)) (I (I (E 0 (I c (E c a))) (I a (E c a))) (I b a)))
def wX : List Letter := [.c,.b,.s,.c,.a,.s,.b,.a,.s,.s,.i,.s,.i]
def rX (a b c : Nat) := (E (I c b) (E (I c a) (I b a)))
def word := wF ++ wD ++ wG ++ wK ++ wL ++ wX
def chunk (a b c : Nat) := [rL a b c,rK a b c,rG a b c,rD a b c,rF a b c]
theorem len : word.length = 100 := by decide
theorem literal (a b c t stk q) :
 word.foldl (inst a c) ⟨t,stack stk,b,q⟩ =
 ⟨rX a b c,stack (chunk a b c ++ t::stk),b,q⟩ := by
 simp only [word,wK,wF,wD,wX,wG,wL,List.foldl_append,List.foldl_cons,List.foldl_nil,
   inst,F.push,CountUp.unpair_pair,chunk,rK,rF,rD,rX,rG,rL]
 rfl
theorem dropped (b c) : c ≠ E (rX 0 b c) b :=
 Loose.compare _ _ _ (termB _ _ _ (bigl _ _ _ (bigl _ _ _ (Nat.le_refl _))))
def kept (a b c : Nat) :=
 if a=0 then chunk a b c else rX a b c :: chunk a b c
inductive Generated : Nat → Prop
| zero : Generated 0
| row (a b c n) (p : 0<c) (q : n ∈ kept a b c) : Generated n
| det {u v} : Generated (E u v) → Generated u → Generated v
def rel (x y) := Generated (I x y)
theorem get (a b c n) (p : 0<c) (q : n ∈ chunk a b c) : Generated n := by
 apply Generated.row a b c _ p
 unfold kept
 split
 · exact q
 · exact List.mem_cons_of_mem _ q
theorem rows : Raw rel := by
 constructor
 · intro x u p q
   exact Or.inl (get u 0 x (rK u 0 x) p (by simp [chunk]))
 · intro x y u p q t
   exact Or.inl (Or.inl (get y u x (rL y u x) p (by simp [chunk])))
 · intro x d e p q
   exact Or.inl (get d e x (rG d e x) p (by simp [chunk]))
 · intro x y u p q f g
   exact Generated.det (get y u x (rD y u x) p (by simp [chunk])) f
 · intro x y u p f g
   exact Or.inr (Generated.det (get u x y (rF u x y) p (by simp [chunk])) g)
 · intro x y u p q f g
   exact Generated.det (Generated.det (Generated.row u y x (rX u y x) p (by simp [kept,Nat.ne_of_gt q])) g) f
theorem valid {r} (v : Model r) {z} (p : Generated z) : ev r z := by
 induction p with
 | zero => exact (atom r 0 0).mpr (v.refl _)
 | det _ _ f h => exact Tiny.mp r f h
 | row a b c n p q =>
   have inner (z) (g : z ∈ chunk a b c) : ev r z := by
     simp only [chunk,List.mem_cons,List.not_mem_nil,or_false] at g
     rcases g with (rfl|rfl|rfl|rfl|rfl)
     · simp only [rL,atom]
       exact v.l _ _ _ p
     · simp only [rK,atom]
       exact v.konst _ _ p
     · simp only [rG,atom]
       exact v.g _ _ _ p
     · simp only [rD,arrow,atom]
       exact ⟨Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left a (show 0<Fresh.tag c from Nat.succ_pos _))))),fun f => v.d _ _ _ p f⟩
     · simp only [rF,arrow,atom]
       exact ⟨Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left a p)),fun f => (v.sym (v.f _ _ _ p (v.sym f)))⟩
   unfold kept at q
   split at q
   · exact inner _ q
   · rename_i ne
     rcases List.mem_cons.mp q with h|h
     · subst n
       have pa := Nat.pos_of_ne_zero ne
       simp only [rX,arrow,atom]
       exact by have t := Tiny.right b pa;exact ⟨Tiny.gt _ t,fun g => ⟨t,fun f => v.cat (v.sym g) f⟩⟩
     · exact inner _ h

theorem complete (no : ¬Generated 2) (l : List (Pos × Pos)) :
 ∃ U, Rising.Cong sig U ∧ Rising.Laws sig U ∧
  ¬U (Rising.eye sig) (Rising.K sig (Rising.eye sig)) ∧
  ∀ a ∈ l, Rising.Split sig U a.1 a.2 :=
 finite rows no l

theorem exclude {V : Type} (m : Cascade.Base V) : ¬Generated 2 :=
 fun h => reject m ((atom _ 0 1).mp (valid (real m) h))

theorem sound {V : Type} (m : Cascade.Algebra V) (c : m.Collection) : ¬Generated 2 := by
 obtain ⟨_,h⟩ := c m.total m.func
 obtain ⟨v⟩ := Cascade.Algebra.make h
 exact exclude v
theorem structural (z) (p : Generated z) : z ≠ 1 ∧ z ≠ 3 := by
 have h := valid Loose.top p
 exact ⟨fun g => Tiny.avoid1 _ (g ▸ h),fun g => Tiny.avoid3 _ (g ▸ h)⟩
#print axioms literal
#print axioms dropped
#print axioms complete
#print axioms sound
#print axioms structural
end Gate45
