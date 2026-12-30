import Start133
import Late133

namespace Firn133
open CountUp (pair stack unpair unpair_pair)
open Gate42 (Generated)
open Port133
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def payload := batchRows 31 0 (CountUp.E 0 31) [] 9
theorem raw : raw133 = payload ++ tail133 := by rfl
theorem positive (l : List Nat) : 0 < stack (l ++ tail133) := append_pos _ _ (by rw [code49]; decide)
theorem borrow_one (x y : Nat) (p : 0<y) :
    pair x y - 1 = pair (x+1) (y-1) := by
  have e : x+1+(y-1)=x+y := by omega
  unfold pair
  rw [e]
  omega

theorem borrow (l : List Nat) :
    stack (l ++ tail133) - 1 = stack (l.map Nat.succ ++ [6,2]) := by
  induction l with
  | nil => decide +kernel
  | cons a l ih =>
    simp only [List.cons_append,List.map_cons,stack]
    rw [borrow_one _ _ (positive l), ih]

def shifted := payload.map Nat.succ ++ [6]

theorem safe : 2 ∉ shifted := by decide +kernel
theorem size : shifted.length = @@SIZE@@ := by decide +kernel
def frame (l : List Nat) (h w : Nat) : State := ⟨⟨0,stack (l ++ [2]),h,0⟩,w⟩

theorem aligned :
    first = frame shifted (Gate42.rLast 0 0 41) 1 := by
  simp only [first,after_eq,raw,borrow,frame,shifted,List.append_assoc]
  rfl

def fresh : State := ⟨⟨0,pair 3 0,0,0⟩,2⟩

theorem regular : arrives fresh ↔ Generated 2 := Ranked133.allLate 2

theorem next_iff (s z : State) (e : advance s = (false,z)) :
    arrives s ↔ arrives z := by
  constructor
  · rintro ⟨_|k,h⟩
    · cases h
    · exact ⟨k,by simpa only [walk,e,Bool.false_or] using h⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1,by simpa only [walk,e,Bool.false_or] using h⟩

theorem step (a : Nat) (l : List Nat) (h w : Nat)
    (pw : w = 1 ∨ w = 0 ∧ h ≠ 2) :
    advance (frame (a::l) h w) = (false,frame l a 0) := by
  have p : stack (l ++ [2]) ≠ 0 := by
    induction l with
    | nil => decide +kernel
    | cons x l ih =>
      simp only [List.cons_append,stack,pair]
      omega
  have u1 : unpair 1 = (1,0) := rfl
  have u0 : unpair 0 = (0,0) := rfl
  rcases pw with rfl|⟨rfl,ne⟩
  · simp only [frame,advance,issue,u1,u0,ite_self,pop,List.cons_append,stack,unpair_pair,p,ite_false]
  · simp only [frame,advance,issue,u0,ne,decide_false,pop,List.cons_append,stack,unpair_pair,p,ite_false]

theorem reset (h w : Nat) (pw : w = 1 ∨ w = 0 ∧ h ≠ 2) :
    advance (frame [] h w) = (false,fresh) := by
  have p : unpair (stack [2]) = (2,0) := rfl
  have u1 : unpair 1 = (1,0) := rfl
  have u0 : unpair 0 = (0,0) := rfl
  rcases pw with rfl|⟨rfl,ne⟩
  · simp only [frame,advance,issue,u1,u0,ite_self,pop,List.nil_append,p,ite_true]
    rfl
  · simp only [frame,advance,issue,u0,ne,decide_false,pop,List.nil_append,p,ite_true]
    rfl

theorem clear (l : List Nat) (h w : Nat)
    (pw : w = 1 ∨ w = 0 ∧ h ≠ 2) (sl : 2 ∉ l) :
    arrives (frame l h w) ↔ Generated 2 := by
  induction l generalizing h w with
  | nil => exact (next_iff _ _ (reset h w pw)).trans regular
  | cons a l ih =>
    have ne : a ≠ 2 := by intro e; exact sl (List.mem_cons.mpr (.inl e.symm))
    exact (next_iff _ _ (step a l h w pw)).trans
      (ih a 0 (.inr ⟨rfl,ne⟩) (fun p => sl (List.mem_cons_of_mem _ p)))

theorem reaches : arrives first ↔ Generated 2 := by
  rw [aligned]
  exact clear _ _ 1 (.inl rfl) safe

#print axioms safe
#print axioms alive
#print axioms borrow
#print axioms aligned
#print axioms regular
#print axioms reaches
end Firn133
