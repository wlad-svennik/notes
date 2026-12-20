import Pair
import Unpair
import Duple
import Emitter

namespace Micro
open Loc
open CountUp (pair unpair I F Letter inst)
abbrev Buf (r c : Nat) (v : F) : Mem := ⟨v.p,c,0,v.l,v.w,r,0,v.t⟩

variable {a : Code} {p q : Nat}

instance (a p x y q) : Decidable (Mov a p x y q) := by unfold Mov; infer_instance
instance (a p x y z q) : Decidable (Dup a p x y z q) := by unfold Dup; infer_instance
instance (a p x q) : Decidable (Unpair a p x q) := by unfold Unpair; infer_instance
instance (a p q) : Decidable (Pair a p q) := by unfold Pair; infer_instance

def Save (a : Code) (p q : Nat) : Prop :=
 Mov a p S L (p+2) ∧ Pair a (p+2) (p+8) ∧ Mov a (p+8) O S q
def Load (a : Code) (p : Nat) (x : Loc) (q : Nat) : Prop :=
 Save a p (p+10) ∧ Dup a (p+10) x L T (p+13) ∧ Mov a (p+13) L x q
def Star (a : Code) (p q : Nat) : Prop :=
 Unpair a p S (p+8) ∧ Pair a (p+8) (p+14) ∧ Dup a (p+14) O T T q
def Field (a : Code) (p : Nat) (x : Loc) (q : Nat) : Prop :=
 Unpair a p W (p+8) ∧ Mov a (p+8) L x q

instance (a p q) : Decidable (Save a p q) := by unfold Save; infer_instance
instance (a p x q) : Decidable (Load a p x q) := by unfold Load; infer_instance
instance (a p q) : Decidable (Star a p q) := by unfold Star; infer_instance
instance (a p x q) : Decidable (Field a p x q) := by unfold Field; infer_instance

theorem Save.run (h : Save a p q) (r c : Nat) (v : F) :
    Steps a p (Buf r c v) q (Buf r c (v.push 0)) := by
 rcases v with ⟨t,s,b,w⟩
 have e := h.1.run (by decide) ⟨b,c,0,s,w,r,0,t⟩
 simp only [add,get,put,Nat.zero_add] at e
 have f := e.trans (h.2.1.run b c s 0 w r t)
 have g := f.trans (h.2.2.run (by decide) _)
 simpa only [Buf,F.push,add,get,put,Nat.zero_add] using g

theorem Load.run {x : Loc} (h : Load a p x q) (r c : Nat) (v : F)
    (e : x=R ∨ x=B ∨ x=C) :
    Steps a p (Buf r c v) q (Buf r c (v.push (get (Buf r c v) x))) := by
 have nl : x ≠ L := by rcases e with rfl|rfl|rfl <;> decide
 have nt : x ≠ T := by rcases e with rfl|rfl|rfl <;> decide
 have a1 := h.1.run r c v
 have a2 := a1.trans (h.2.1.run nl nt _)
 have a3 := a2.trans (h.2.2.run (Ne.symm nl) _)
 rcases e with rfl|rfl|rfl <;>
   simpa only [Buf,F.push,add,get,put,Nat.zero_add] using a3

theorem Star.run (h : Star a p q) (r c : Nat) (v : F) :
    Steps a p (Buf r c v) q (Buf r c (inst r c v .s)) := by
 rcases v with ⟨t,s,b,w⟩
 have e := h.1.run ⟨b,c,0,s,w,r,0,t⟩ rfl rfl (by decide) (by decide)
 have f := e.trans (h.2.1.run b c (unpair s).1 (unpair s).2 w r t)
 have g := f.trans (h.2.2.run (by decide) (by decide) _)
 simpa only [Buf,inst,I,add,get,put,Nat.zero_add,Nat.two_mul] using g

theorem Field.runB (h : Field a p B q) (r c : Nat) (v : F) :
    Steps a p (Buf r c v) q (Buf r c (inst r c v .f)) := by
 have e := h.1.run (Buf r c v) rfl rfl (by decide) (by decide)
 exact e.trans (h.2.run (by decide) _)

theorem Field.runR (h : Field a p R q) (b c s w t : Nat) :
    Steps a p ⟨b,c,0,s,w,0,0,t⟩ q ⟨b,c,0,s,(unpair w).2,(unpair w).1,0,t⟩ := by
 have e := h.1.run ⟨b,c,0,s,w,0,0,t⟩ rfl rfl (by decide) (by decide)
 have f := e.trans (h.2.run (by decide) _)
 simpa only [add,get,put,Nat.zero_add] using f

def tile (a : Code) (p q : Nat) : Letter → Bool
 | .a => decide (Load a p R q)
 | .b => decide (Load a p B q)
 | .c => decide (Load a p C q)
 | .z => decide (Save a p q)
 | .s => decide (Star a p q)
 | .i => decide (a p = .up T q)
 | .f => decide (Field a p B q)

theorem tile_ok {x : Letter} (h : tile a p q x = true) (r c : Nat) (v : F) :
    Steps a p (Buf r c v) q (Buf r c (inst r c v x)) := by
 cases x <;> simp only [tile,decide_eq_true_eq] at h
 · exact h.run r c v (.inl rfl)
 · exact h.run r c v (.inr (.inl rfl))
 · exact h.run r c v (.inr (.inr rfl))
 · exact h.run r c v
 · exact h.run r c v
 · exact .tick h
 · exact h.runB r c v

def width : Letter → Nat
 | .a | .b | .c => 15
 | .z | .f => 10
 | .s => 17
 | .i => 1

def fits (a : Code) (q : Nat) : Nat → List Letter → Bool
 | _,[] => false
 | p,[x] => tile a p q x
 | p,x::y::l => tile a p (p+width x) x && fits a q (p+width x) (y::l)

theorem fits_ok {l} (h : fits a q p l = true) (r c : Nat) (v : F) :
    Steps a p (Buf r c v) q (Buf r c (l.foldl (inst r c) v)) := by
 induction l generalizing v p with
 | nil => contradiction
 | cons x l ih =>
   cases l with
   | nil => exact tile_ok (x:=x) h r c v
   | cons y l =>
     rw [fits,Bool.and_eq_true] at h
     exact (tile_ok h.1 r c v).trans (ih h.2 (inst r c v x))

#print axioms fits_ok
end Micro
