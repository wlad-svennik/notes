import Cursor
import SharedWord

namespace Port133
open CountUp (pair unpair E F inst)
structure Reg where
  t : Nat
  l : Nat
  h : Nat
  p : Nat
structure State where
  r : Reg
  w : Nat
def pop (t l : Nat) : Reg := ⟨t,(unpair l).2,(unpair l).1,0⟩
def execute (h : Nat) (r : F) : Nat → F
  | 0 => Shared.word.foldl (inst 0 (h+1)) r
  | k+1 => execute (h+1) (Shared.word.foldl (inst (k+1) (h+1)) r) k
def finish (cache : Nat) (r : F) : Nat × Nat × Nat :=
  (if cache = E r.t r.p then r.p else 0, (unpair r.l).2, (unpair r.l).1)
def header (h : Nat) (r : F) : F := ⟨E 0 h,pair r.t r.l,r.p,r.w⟩
def issue (m : Reg) (n : Nat) : Bool × Reg × Nat :=
  let a := unpair n
  let b := unpair a.2
  let v := m.p+b.1
  match a.1 with
  | 0 => (decide (m.h=2),{pop m.t m.l with p:=v},b.2)
  | 1 => (false,pop (if m.h=E m.t v then v else 0) m.l,b.2)
  | k+2 =>
    let r := execute m.h (header m.h ⟨m.t,m.l,v,b.2⟩) k
    let z := finish (m.h+k+1) r
    (false,⟨z.1,z.2.1,z.2.2,0⟩,r.w)
def advance (s : State) : Bool × State :=
  let a := issue s.r s.w
  let r := a.2.1
  (a.1, if r.l=0 then ⟨⟨0,pair (r.h+1+r.t) 0,0,r.p⟩,r.h+a.2.2⟩ else ⟨r,a.2.2⟩)
def walk (s : State) : Nat → Bool × State
  | 0 => (false,s)
  | k+1 =>
    let a := advance s
    let b := walk a.2 k
    (a.1 || b.1,b.2)
def arrives (s : State) : Prop := ∃ k, (walk s k).1 = true
def initial : F := execute 30 ⟨E 0 30,49,0,0⟩ 9
def after : Reg := pop 0 initial.l
def first : State := ⟨{after with l:=after.l-1},1⟩
end Port133
