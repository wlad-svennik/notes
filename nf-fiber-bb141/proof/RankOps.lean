import Store133
import Shift142

/-! One field, with the rank stored in p and the shared argument in the
field itself. Zero fields pop a cache entry. Positive fields are MODE if
the rank register is zero, and otherwise request an AX of rank p-1. -/
namespace RankField
open CountUp (I E pair)
open Ranked133 (M Cmd step feed gen good)
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def gain (h : Nat) : Nat := if h=0 then 0 else 1

theorem gain_high {h} (p : 3 ≤ h) : gain h = 1 := by
  unfold gain; split <;> omega

def legacy (p h : Nat) : Nat → Cmd
 | 0 => .man (p + gain h)
 | d+1 => match p with
    | 0 => .mode d
    | k+1 => .ax d k

def tick (m : M) (d : Nat) := step {m with p:=0} (legacy m.p m.h d)

@[simp] theorem man (t l h p) : tick ⟨t,l,h,p⟩ 0 =
    ⟨t,l.tail,l.headD 0,p+gain h⟩ := by
  simp [tick,legacy,step,feed]
@[simp] theorem mode (t l h d) : tick ⟨t,l,h,0⟩ (d+1) =
    ⟨if h=E t d then d else 0,l.tail,l.headD 0,0⟩ := by
  simp [tick,legacy,step,feed]
@[simp] theorem ax (t l h d k) : tick ⟨t,l,h,k+1⟩ (d+1) =
    feed 0 (gen h d k ++ E 0 h :: t :: l) := by
  simp [tick,legacy,step]

abbrev Script := List Nat
def exec (m : M) : Script → M
 | [] => m
 | d::w => exec (tick m d) w

@[simp] theorem cat (m : M) (u v : Script) :
    exec m (u ++ v) = exec (exec m u) v := by
  induction u generalizing m with
  | nil => rfl
  | cons _ _ ih => exact ih _

def stop (m : M) (d : Nat) := Ranked133.stop m (legacy m.p m.h d)
def flag (m : M) (d : Nat) := Ranked133.flag m (legacy m.p m.h d)
def Hit (m : M) (w : Script) := ∃ u v, w = u ++ 0::v ∧ (exec m u).h = 2

theorem hit_cons (m d w) : Hit m (d::w) ↔ flag m d = true ∨ Hit (tick m d) w := by
  have b : flag m d = true ↔ d=0 ∧ m.h=2 := by
    cases d with
    | zero => simp [flag,legacy,Ranked133.flag]
    | succ d => cases h : m.p <;> simp [flag,legacy,h,Ranked133.flag]
  rw [b]
  constructor
  · rintro ⟨_|⟨x,v⟩,r,e,h⟩
    · cases e;exact Or.inl ⟨rfl,h⟩
    · cases e;exact Or.inr ⟨_,_,rfl,h⟩
  · rintro (⟨rfl,h⟩|⟨v,r,rfl,h⟩)
    · exact ⟨[],_,rfl,h⟩
    · exact ⟨d::v,_,rfl,h⟩

theorem sound {m : M} {w} (g : good m) (h : Hit m w) : Gate42.Generated 2 := by
  obtain ⟨u,_,_,e⟩ := h
  have safe (m : M) (u : Script) (b : good m) : good (exec m u) := by
    induction u generalizing m with
    | nil => exact b
    | cons d u ih =>
      exact ih (tick m d) (Ranked133.good_step (m:={m with p:=0}) b _)
  have a := (safe m u g).2.1
  rw [e] at a
  exact a.even rfl

theorem noempty {m : M} (hs : m.s ≠ []) (d : Nat) : stop m d = false :=
  Ranked133.noempty hs _

theorem loss (m : M) (d : Nat) : m.s.length ≤ (tick m d).s.length+1 :=
  Ranked133.drop_le {m with p:=0} _

theorem cost (m : M) (d : Nat) : (tick m d).t ≤ m.t+d := by
  obtain ⟨t,l,h,p⟩ := m
  cases d with
  | zero => simp
  | succ d =>
    cases p with
    | zero => rw [mode];dsimp;split <;> omega
    | succ p => rw [ax];exact Nat.zero_le _

def count (k : Nat) := 7*k+6
theorem genlen (h u k : Nat) : (gen h u k).length = count k :=
  Ranked133.genlen _ _ _
theorem count_pos (k : Nat) : 5*(k+1) ≤ count k := by unfold count; omega
open Gate42 (rF rD rK rG rL rX)
open Loose (bigl bigr termB)
theorem chunk_high (a b c : Nat) (hc : 0<c) :
    ∀ y ∈ Shared.chunk a b c, 3 ≤ y := by
  have ec : 3 ≤ E 0 c := by
    have := CountUp.le_right 0 c
    unfold E; omega
  have ic (x : Nat) : 2 ≤ I x c := by have := CountUp.le_right x c;omega
  intro y hy
  simp only [Shared.chunk,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · apply termB;apply bigr
    have := CountUp.le_right (I a c) (I b c)
    have := ic b;omega
  · exact bigr _ _ _ (bigl _ _ _ (bigl _ _ _ ec))
  · rw [rD,E]
    have z : 2 ≤ I (I b c) (I (I (I (E 0 c) b) a) a) := bigl _ _ _ (ic b)
    omega
  · exact bigl _ _ _ (bigl _ _ _ (bigr _ _ _ ec))
  · apply termB
    apply bigr
    rw [E]
    have z : 2 ≤ I (I a c) (I b c) := bigl _ _ _ (ic a)
    omega
  · exact bigr _ _ _ (bigl _ _ _ (bigr _ _ _ ec))

theorem gen_high (h u k : Nat) : ∀ y ∈ gen h u k, 3 ≤ y := by
  induction k generalizing h with
  | zero => exact chunk_high 0 u (h+1) (Nat.zero_lt_succ _)
  | succ k ih =>
    intro y hy
    rw [gen] at hy
    rcases List.mem_append.mp hy with p | p
    · exact ih _ _ p
    simp only [Shared.kept,Nat.succ_ne_zero,ite_false,List.mem_cons] at p
    rcases p with rfl | p
    · apply bigr;apply bigl
      have := CountUp.le_left (h+1) 0
      rw [E];omega
    · exact chunk_high _ _ _ (Nat.zero_lt_succ _) _ p

#print axioms sound
end RankField

