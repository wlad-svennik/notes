import CascadeWord
namespace Cascade
open CountUp (I E pair unpair pair_unpair unpair_pair left_le right_le)
def kept (j t u d e : Nat) :=
 let tail := chunk t (j+1) u d e
 if t = 0 then tail else X (j+1) (u+d+e) t :: tail
inductive Generated : Nat → Prop
| zero : Generated 0
| row (j t u d e z) (p : z ∈ kept j t u d e) : Generated z
| mp {x y} : Generated (I x y) → Generated x → Generated y
theorem get (j t u d e z) (p : z ∈ chunk t (j+1) u d e) : Generated z := by
 apply Generated.row j t u d e
 unfold kept
 split
 · exact p
 · exact List.mem_cons_of_mem _ p

def Rel (a b) := Generated (E a b)
theorem rows : Rows Rel := by
 constructor
 · intro x y z t p q h
   apply Generated.mp (x := E y x) _ h
   change Generated (lift x y z t)
   apply get (x-1) t y 0 (z-y)
   simp [chunk,Nat.sub_add_cancel p,Nat.add_sub_of_le q]
 · intro x y c b p q h
   apply Generated.mp (x := E x y) _ h
   change Generated (G y x c b)
   apply get (y-1) b x (c-x) 0
   simp [chunk,Nat.sub_add_cancel p,Nat.add_sub_of_le q]
 · intro x y p
   change Generated (D x y)
   apply get (x-1) y y 0 0
   simp [chunk,Nat.sub_add_cancel p]
 · intro x y u p q l r
   apply Generated.mp (x := E x u) _ r
   apply Generated.mp (x := E y u) _ l
   change Generated (X x y u)
   apply Generated.row (x-1) u y 0 0
   simp [kept,Nat.sub_add_cancel p,Nat.ne_of_gt q]
 · intro x y u p
   change Generated (L x u y)
   apply get (x-1) u y 0 0
   simp [chunk,Nat.sub_add_cancel p]
def fst (n : Nat) := (unpair (n/2)).2
def snd (n : Nat) := (unpair (n/2)).1
theorem smaller (n : Nat) (p : 0<n) : fst n<n ∧ snd n<n := by
 have e := pair_unpair (n/2)
 have a := left_le (unpair (n/2)).1 (unpair (n/2)).2
 have b := right_le (unpair (n/2)).1 (unpair (n/2)).2
 unfold fst snd
 omega
theorem unI (x y) : fst (I x y)=x ∧ snd (I x y)=y ∧ I x y % 2=0 := by
 simp [fst,snd,I]
theorem unE (x y) : fst (E x y)=x ∧ snd (E x y)=y ∧ E x y % 2=1 := by
 simp [fst,snd,E,I,show (2*pair y x+1)/2=pair y x by omega]
variable (r : Nat → Nat → Prop)
def ev (n : Nat) : Prop :=
 if _p : 0<n then
   if n%2=0 then (ev (fst n) → ev (snd n))
   else r (fst n) (snd n)
 else True
termination_by n
decreasing_by all_goals first | exact (smaller n _p).1 | exact (smaller n _p).2

theorem unit : ev r 0 := by rw [ev];exact True.intro
theorem atom (x y) : ev r (E x y) ↔ r x y := by
 have ⟨p,q,e⟩ := unE x y
 rw [ev,dite_eq_left (by unfold E;omega),ite_eq_right (by omega),p,q]
theorem arrow (x y) : ev r (I x y) ↔ (ev r x → ev r y) := by
 have ⟨p,q,e⟩ := unI x y
 by_cases z : I x y = 0
 · have g := CountUp.le_left x y
   have f := CountUp.le_right x y
   obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
   exact ⟨fun _ _ => unit r,fun _ => unit r⟩
 · rw [ev,dite_eq_left (by omega),ite_eq_left e,p,q]


theorem valid (v : Rows r) {z} (g : Generated z) : ev r z := by
 induction g with
 | zero => exact unit r
 | mp _ _ a b => exact (arrow r _ _).mp a b
 | row j t u d e z p =>
   have q : ∀ m, m ∈ chunk t (j+1) u d e → ev r m := by
     intro m h
     simp only [chunk,List.mem_cons,List.not_mem_nil,or_false] at h
     rcases h with (rfl|rfl|rfl|rfl)
     · simp only [lift,arrow,atom]; exact v.lift _ _ _ _ (Nat.succ_pos _) (Nat.le_add_right _ _)
     · simp only [L,atom]; exact v.lens _ _ _ (Nat.succ_pos _)
     · simp only [G,arrow,atom]; exact v.abst _ _ _ _ (Nat.succ_pos _) (Nat.le_add_right _ _)
     · simp only [D,atom]; exact v.diag _ _ (Nat.succ_pos _)
   unfold kept at p
   split at p
   · exact q _ p
   · rename_i h
     rcases List.mem_cons.mp p with (rfl|p)
     · simp only [X,arrow,atom];exact v.ext _ _ _ (Nat.succ_pos _) (Nat.pos_of_ne_zero h)
     · exact q _ p

theorem criterion : ¬Generated 3 ↔ ∃ w, Rows w ∧ ¬w 0 1 := by
 constructor
 · intro h
   exact ⟨Rel,rows,h⟩
 · rintro ⟨w,v,h⟩ g
   exact h ((atom w 0 1).mp (valid w v g))
#print axioms criterion
end Cascade
