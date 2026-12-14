/- Exact pinned NF132 Gate42 source, with only the namespace renamed.
Source: elliotglazer/busy-beaver, commit 0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b,
research-notes/nf132-20261210/predecessor/lean/Gate42.lean.
Upstream authorship and mathematical content are preserved. -/
import Weak143
namespace NF132Original
open CountUp (I E Letter stack inst F)
open Weak (Raw finite)
open Loose (Model real reject bigl bigr termB Pos sig)
open Tiny (ev atom arrow)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
def wL : List Letter := [.z,.c,.c,.b,.s,.i,.s,.s,.i,.b,.c,.b,.s,.i,.s,.s,.a,.b,.s,.s,.z,.c,.s,.i,.b,.s,.a,.c,.s,.s,.s]
def rL (a b c : Nat) := (I (I (I (E 0 (I c (E c b))) (I b (E c b))) (I a b)) (I (I (E 0 c) b) (I a c)))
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
theorem len : word.length = 100 := by decide
theorem literal (a b c t stk q) :
 word.foldl (inst a c) ⟨t,stack stk,b,q⟩ =
 ⟨rX a b c,stack (chunk a b c ++ t::stk),b,q⟩ := by
 simp only [word,wK,wF,wD,wX,wG,wL,List.foldl_append,List.foldl_cons,List.foldl_nil,
   inst,F.push,CountUp.unpair_pair,chunk,rK,rF,rD,rX,rG,rL]
 rfl
theorem dropped (b c) : c ≠ E (rX 0 b c) b :=
 Loose.compare _ _ _ (termB _ _ _ (bigr _ _ _ (termB _ _ _ (bigr _ _ _ (bigr _ _ _ (Nat.le_refl _))))))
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
   exact Or.inl (Or.inr (get u y x (rL u y x) p (by simp [chunk])))
 · intro x d e p q
   exact Or.inr (get e d x (rG e d x) p (by simp [chunk]))
 · intro x y u p q f g
   exact Generated.det (get u y x (rD u y x) p (by simp [chunk])) f
 · intro x y u _ q f _
   exact Or.inl (Generated.det (get x y u (rF x y u) q (by simp [chunk])) f)
 · intro x y u p q f g
   exact Generated.det (Generated.det (Generated.row x y u (rX x y u) q (by simp [kept,Nat.ne_of_gt p])) g) f
theorem valid {r} (v : Model r) {z} (p : Generated z) : ev r z := by
 induction p with
 | zero => exact (atom r 0 0).mpr (v.refl _)
 | det _ _ f h => exact Tiny.mp r f h
 | row a b c n p q =>
   have inner (z) (g : z ∈ chunk a b c) : ev r z := by
     simp only [chunk,List.mem_cons,List.not_mem_nil,or_false] at g
     rcases g with (rfl|rfl|rfl|rfl|rfl)
     · simp only [rG,atom]
       exact v.sym (v.g _ _ _ p)
     · simp only [rD,arrow,atom]
       exact ⟨Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left _ (Nat.zero_lt_of_lt (Tiny.left b (show 0<Fresh.tag c from Nat.succ_pos _))))),fun f => v.d _ _ _ p f⟩
     · simp only [rK,atom]
       exact v.konst _ _ p
     · simp only [rF,arrow,atom]
       refine ⟨Tiny.left _ (Nat.zero_lt_of_lt (Tiny.right a p)),?_⟩
       intro f
       by_cases pa : 0<a
       · exact v.sym (v.f _ _ _ pa (v.sym f))
       by_cases pb : 0<b
       · exact v.f _ _ _ pb f
       rw [Nat.eq_zero_of_not_pos pa,Nat.eq_zero_of_not_pos pb]
       exact v.refl _
     · simp only [rL,atom]
       exact v.sym (v.l _ _ _ p)
   unfold kept at q
   split at q
   · exact inner _ q
   · rename_i _ne
     rcases List.mem_cons.mp q with h|h
     · subst n
       simp only [rX,arrow,atom]
       exact by have t := Tiny.right b p;exact ⟨Tiny.gt _ t,fun g => ⟨t,fun f => v.cat (v.sym g) f⟩⟩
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
end NF132Original
