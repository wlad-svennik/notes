import Boot
import Std

namespace Unary
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev Bits := List Bool
abbrev z (a : Bits) := false :: a
abbrev i (a : Bits) := true :: a
def val : Bits → Nat
 | [] => 0
 | b :: xs => b.toNat + 2 * val xs

def top (a : Bits) := a.headD false
@[simp] theorem low (a : Bits) : val a % 2 = (top a).toNat := by
  cases a with
  | nil => rfl
  | cons b a => cases b <;> simp [val,top] <;> omega
@[simp] theorem high (a : Bits) : val a / 2 = val a.tail := by
  cases a with
  | nil => rfl
  | cons b a => cases b <;> simp [val] <;> omega

structure Cell where
  q : Nat
  l : Bits
  r : Bits

abbrev rt := Cell.mk
def lt (q : Nat) (l r : Bits) : Cell := rt q l.tail (top l :: r)
def lift (s : Cell) (p : Int) : Boot.Ray := ⟨s.q, p, val s.l, val s.r⟩
def code (q : Nat) (b : Bool) : Nat :=
  (Probe.table / (2^(10*(2*q+b.toNat))))%1024
def move (u : Nat) (l r : Bits) :=
  let w := decide (u%2=1)
  if u/2%2=1 then rt (u/4) (w::l) r
  else lt (u/4) l (w::r)
def step (s : Cell) :=
  if s.q=@@STATES@@ then s else move (code s.q (top s.r)) s.l s.r.tail
def run : Nat → Cell → Cell
 | 0,s => s
 | n+1,s => run n (step s)

theorem written (u : Nat) : (decide (u%2=1)).toNat = u%2 := by
  by_cases h : u%2 = 1
  · simp [h]
  · have : u%2 = 0 := by omega
    simp [this]

theorem step_lift (s : Cell) (p : Int) : ∃ t, Boot.step (lift s p) = lift (step s) t := by
  rcases s with ⟨q,l,r⟩
  by_cases h : q=@@STATES@@
  · exact ⟨p,by simp [Boot.step,step,lift,h]⟩

  by_cases d : code q (top r) / 2 % 2 = 1
  · refine ⟨p+1,?_⟩
    simp only [Boot.step, lift, h, ↓reduceIte, low, high, step, move, rt]
    unfold code at *
    simp only [d, ↓reduceIte, val, written, Nat.add_comm (2 * val l)]
  · refine ⟨p-1,?_⟩
    simp only [Boot.step, lift, h, ↓reduceIte, low, high, step, move]
    unfold code at *
    simp only [d, ↓reduceIte, lt, rt, val, written]

theorem run_lift (n : Nat) (s : Cell) (p : Int) :
    ∃ t, Boot.run n (lift s p) = lift (run n s) t := by
  induction n generalizing s p with
  | zero => exact ⟨p,rfl⟩
  | succ n ih =>
    obtain ⟨p',e⟩ := step_lift s p
    rw [Boot.run,e,run]
    exact ih _ _

def Go (a b : Cell) : Prop := ∀ p, ∃ n t, Boot.run n (lift a p) = lift b t
theorem Go.trans {a b c : Cell} (u : Go a b) (v : Go b c) : Go a c := by
  intro p
  obtain ⟨n,t,h⟩ := u p
  obtain ⟨m,t',h'⟩ := v t
  exact ⟨n+m,t',by rw [Boot.add,h,h']⟩
theorem go {a b : Cell} (n : Nat) (h : run n a = b) : Go a b := by
  intro p
  obtain ⟨t,e⟩ := run_lift n a p
  exact ⟨n,t,by rw [e,h]⟩

end Unary
