import File
import Scanner

namespace Wall
open Unary
set_option maxRecDepth 10000

structure Node where
  b : Bool
  j : Slot
  zero : Nat
  digits : Nat
  yes : Nat
  no : Nat

def Node.word (d : Node) := i (bits 49 d.digits ++ suffix)
def Node.sel (d : Node) := selector d.b d.j.val
def Node.dst (d : Node) (ok : Bool) := if ok then d.yes else d.no
def Node.jump (d : Node) (ok : Bool) := rt (ret ok) [] d.word
def Node.mask (d : Node) (ok : Bool) := okMask d.zero d.b d.j ok
def Node.valid (d : Node) (ok : Bool) :=
  if d.b then ok else (!ok || !d.zero.testBit d.j.val)

theorem possible {d : Node} {v : Regs} (h : Holds d.zero v) :
    d.valid (works d.b (v d.j)) = true := by
  cases e : d.b
  · cases m : d.zero.testBit d.j.val
    · simp [Node.valid,e,m]
    · simp [Node.valid,e,(failed h _ m).1]
  · simp [Node.valid,e,works]

structure Graph where
  node : Nat → Node
  halt : Nat

def attached (a : Cell) (f : Bits) := rt a.q (a.l ++ f) a.r
def drive (a : Cell) (v : Regs) (pad : Nat) := attached a (stored (fileList v) pad)
def port (d : Node) (v : Regs) (p : Nat) :=
  lt d.sel (stored (fileList v) p) d.word

def active (g : Graph) (pc : Nat) (v : Regs) (pad : Nat) (a : Cell) : Prop :=
  if pc=g.halt then stop a else
    pc<g.halt ∧ Holds (g.node pc).zero v ∧ Go a (port (g.node pc) v pad)

theorem backward {g : Graph} {pc : Nat} {v : Regs} {pad : Nat} {a b : Cell}
    (e : Go a b) (h : active g pc v pad b) : active g pc v pad a := by
  unfold active at *
  by_cases eq : pc = g.halt <;> simp only [eq, ↓reduceIte] at h ⊢
  · exact earlier e [] .stop h
  · exact ⟨h.1,h.2.1,e.trans h.2.2⟩

def toSlot (q : Nat) : Slot := ⟨(q-17)%8, Nat.mod_lt _ (by decide)⟩

def check (g : Graph) (pc z : Nat) : Nat → Cell → Bool
  | 0,_ => false
  | k+1,a =>
    match scan fuel a with
    | .bad => false
    | .stop => decide (pc=g.halt)
    | .issue q w =>
      let d := g.node pc
      if q=d.sel then
        decide (pc<g.halt) && decide (d.zero &&& z = d.zero) && decide (w=d.word)
      else
        match w with
        | true::r =>
          let j := toSlot q
          decide (q=selector false j.val) && z.testBit j.val && decide (j.val < 7) &&
            check g pc z k (rt (ret false) [] (i r))
        | _ => false

theorem checked {g : Graph} {pc z : Nat} {v : Regs} (hz : Holds z v) (pad : Nat)
   {k : Nat} {a : Cell} (h : check g pc z k a = true) : active g pc v pad (drive a v pad) := by
  induction k generalizing a with
  | zero => simp [check] at h
  | succ n ih =>
    have e := sound fuel a (stored (fileList v) pad)
    cases hs : scan fuel a with
    | bad => simp [check,hs] at h
    | stop =>
       rw [hs] at e
       simp only [check,hs,decide_eq_true_eq] at h
       rw [active,ite_eq_left h]
       exact e
    | issue q w =>
       rw [hs] at e
       change Go (drive a v pad) (lt q (stored (fileList v) pad) w) at e
       simp only [check,hs] at h
       split at h
       next matchq =>
         simp only [Bool.and_eq_true,decide_eq_true_eq] at h
         obtain ⟨⟨hp,hm⟩,hw⟩ := h
         rw [active,ite_eq_right (Nat.ne_of_lt hp)]
         rw [matchq,hw] at e
         exact ⟨hp,weakMask hz hm,e⟩
       next =>
         cases w with
         | nil => contradiction
         | cons b r =>
           cases b with
           | false => contradiction
           | true =>
             simp only [Bool.and_eq_true,decide_eq_true_eq] at h
             obtain ⟨⟨⟨sel,hbit⟩,_⟩,hn⟩ := h
             have f := file_progress false (toSlot q) v pad r
             obtain ⟨df,du⟩ := failed hz _ hbit
             rw [df,du] at f
             rw [sel] at e
             have prog := e.thenProg f
             apply backward _ (ih hn)
             intro p
             obtain ⟨m,_,t,u⟩ := prog p
             exact ⟨m,t,u⟩

def branch (g : Graph) (d : Node) (ok : Bool) : Bool :=
  !d.valid ok || check g (d.dst ok) (d.mask ok) 6 (d.jump ok)

def row (g : Graph) (pc : Nat) := branch g (g.node pc) true && branch g (g.node pc) false
def Closed (g : Graph) := ∀ pc, pc<g.halt → row g pc = true

def next (g : Graph) (s : Nat × Regs) : Nat × Regs :=
  let d := g.node s.1
  (d.dst (works d.b (s.2 d.j)),upd s.2 d.j d.b)

theorem advance {g : Graph} (h : Closed g) (s : Nat × Regs) {p : Nat} {a : Cell}
    (hs : active g s.1 s.2 p a) (alive : s.1 ≠ g.halt) :
    ∃ b pad, Prog a b ∧ active g (next g s).1 (next g s).2 pad b := by
  rw [active,ite_eq_right alive] at hs
  obtain ⟨bound,hz,ha⟩ := hs
  let d := g.node s.1
  let v := s.2
  let ok := works d.b (v d.j)
  have both := Bool.and_eq_true _ _ |>.mp (h _ bound)
  have br : branch g d ok = true := by
    cases ok
    · exact both.2
    · exact both.1
  have ho : d.valid ok = true := possible hz
  simp only [branch,ho,Bool.not_true,Bool.false_or] at br
  have e := checked (newMask hz d.b d.j) (p + ok.toNat) br
  exact ⟨_,_,ha.thenProg (file_progress d.b d.j v p (bits 49 d.digits ++ suffix)),e⟩

#print axioms checked
#print axioms advance
end Wall
