import Std

/- R. Gutin. A necessary test for one rejected NF + CS program.
   The constructors are the fully detached Horn rules of Rejected.txt.
   We even allow the last row at a = 0. -/
namespace Obstruction

def pair (x y : Nat) := (x+y)*(x+y+1)/2 + y
def I (x y : Nat) := 2 * pair y x
def E (x y : Nat) := I x y + 1

inductive Derives : Nat → Nat → Prop
  | zero : Derives 0 0
  | G (a b c : Nat) : 0 < c → Derives (I (I (I 1 b) a) c) (I (I b (E 0 c)) (I a c))
  | X (a b c : Nat) : 0 < c → Derives c a → Derives c b → Derives a b
  | L (a b c : Nat) : 0 < c → Derives (I (I (E 0 (I c (E c (I c b)))) (I b (E c (I c b)))) (I a b)) (I (I (E 0 c) b) (I a c))
  | D (a b c : Nat) : 0 < c → Derives c b → Derives a (I (I (E 0 c) b) a)
  | K (a c : Nat) : 0 < c → Derives c (I (I 0 (E 0 c)) (I a c))
  | F (a b c : Nat) : 0 < c → Derives c a → Derives (I c b) (I a b)
  | S (b c : Nat) : 0 < c → Derives (I (I (E 0 (I c (I (E c 0) 0))) (I c (E 0 (I c b)))) (I c b)) (I (E c 0) (E 0 (I c b)))

def Safe (x y : Nat) : Prop :=
  (0 < x ∧ 0 < y) ∨ (x = 0 ∧ y % 2 = 0)

theorem pos {x y} (h : Safe x y) (p : 0 < x) : 0 < y := by
  unfold Safe at h
  omega

theorem left {x y} (p : 0 < x) : 0 < I x y := by
  unfold I pair
  omega

theorem right {x y} (p : 0 < y) : 0 < I x y := by
  have h : 1 * 2 ≤ (y+x)*(y+x+1) := Nat.mul_le_mul (by omega) (by omega)
  unfold I pair
  omega

theorem tag {x y} : 0 < E x y := Nat.succ_pos _

theorem safe {x y} (p : Derives x y) : Safe x y := by
  induction p with
  | zero => exact .inr ⟨rfl, rfl⟩
  | G a b c hc => exact .inl ⟨right hc, right (right hc)⟩
  | X a b c hc _ _ ha hb => exact .inl ⟨pos ha hc, pos hb hc⟩
  | L a b c hc => exact .inl ⟨left (left tag), right (right hc)⟩
  | D a b c hc _ _ =>
    by_cases pa : 0 < a
    · exact .inl ⟨pa, left (left tag)⟩
    · exact .inr ⟨by omega, by unfold I; omega⟩
  | K a c hc => exact .inl ⟨hc, right (right hc)⟩
  | F a b c hc _ ha => exact .inl ⟨left hc, left (pos ha hc)⟩
  | S b c hc => exact .inl ⟨right (left hc), left tag⟩

theorem excluded : ¬ Derives 0 1 := by
  intro h
  have k := safe h
  unfold Safe at k
  omega

#print axioms excluded
end Obstruction
