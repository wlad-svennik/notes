import Progress

namespace Wall
open Unary

inductive Exit where
 | issue (q : Nat) (r : Bits)
 | stop
 | bad
 deriving DecidableEq, Repr

def scan : Nat → Cell → Exit
 | 0,_ => .bad
 | n+1,a =>
   if a.q = @@STATES@@ then .stop
   else match a.r with
   | [] => .bad
   | b::r =>
     let u := code a.q b
     let w := decide (u%2=1)
     if u/2%2=1 then scan n (rt (u/4) (w::a.l) r)
     else match a.l with
     | [] => .issue (u/4) (w::r)
     | c::l => scan n (rt (u/4) l (c::w::r))

def stop (a : Cell) : Prop := ∀ p, ∃ n, (Boot.run n (lift a p)).q = @@STATES@@

def reaches (a : Cell) (l : Bits) : Exit → Prop
 | .bad => True
 | .stop => stop a
 | .issue q w => Go a (lt q l w)

theorem earlier {a b : Cell} (h : Go a b) (l : Bits) (e : Exit)
    (g : reaches b l e) : reaches a l e := by
 cases e with
 | bad => trivial
 | issue q w => exact h.trans g
 | stop =>
   intro p
   obtain ⟨n,t,h'⟩ := h p
   obtain ⟨m,g'⟩ := g t
   exact ⟨n+m,by rw [Boot.add,h',g']⟩

theorem idgo (a : Cell) : Go a a := go 0 rfl

/-- Append the unbounded file to the unused portion of the finite window. -/
theorem sound (fuel : Nat) (a : Cell) (f : Bits) :
    reaches (rt a.q (a.l ++ f) a.r) f (scan fuel a) := by
 induction fuel generalizing a with
 | zero => trivial
 | succ n ih =>
   rcases a with ⟨q,l,r⟩
   by_cases h : q=@@STATES@@
   · simp only [scan,h,↓reduceIte,reaches]
     intro p
     exact ⟨0,rfl⟩
   cases r with
   | nil => simp [scan,h,reaches]
   | cons b r =>
     let u := code q b
     let w := decide (u%2=1)
     have g : Go (rt q (l++f) (b::r)) (move u (l++f) r) := by
       apply go 1
       exact atCell _ _ _ _ h
     simp only [scan,h,↓reduceIte]
     apply earlier g
     by_cases d : u/2%2=1
     · change reaches (move u _ _) _ (if u/2%2=1 then _ else _)
       rw [ite_eq_left d,move,ite_eq_left d]
       exact ih (rt (u/4) (w::l) r)
     · change reaches (move u _ _) _ (if u/2%2=1 then _ else _)
       rw [ite_eq_right d,move,ite_eq_right d]
       cases l with
       | nil => exact idgo _
       | cons c l => exact ih (rt (u/4) l (c::w::r))

def bits : Nat → Nat → Bits
 | 0,_ => []
 | n+1,x => decide (x%2=1)::bits n (x/2)

-- The first eleven bits of the right ray contain the last address bit and the guard.
-- The remaining high part of the initial ray follows every control window.
def suffix : Bits := bits 3 4
def call (b : Bool) (x : Nat) := rt (ret b) [] (bits 50 x ++ suffix)
def enter := rt 127 (bits 39 549755813716) (bits 11 1699 ++ suffix)
def fuel := 450
#print axioms sound
end Wall
