import SevenRows

/- A countably branching tagged tree suffices. Each table is an orbit
   starting at o, indexed by Nat. A repeated value has the same next
   value for every occurrence, even in an eventually periodic orbit. -/
namespace FusionModel.Orbit
open Points Classical
noncomputable section
inductive P where
  | o
  | pair (x y : P)
  | tab (path : Nat → P)
open P

def orbit (f : P → P) : Nat → P
  | 0 => o
  | n+1 => f (orbit f n)
def read (x y : P) : P :=
  match x with
  | .o => o
  | .pair a t => if a=y then t else o
  | .tab path => if h : ∃ i, path i = y then path (h.choose+1) else o

theorem atOrbit (f : P → P) (y : P) (h : ∃ i, orbit f i = y) :
    read (tab (orbit f)) y = f y := by
  simp only [read,dite_eq_left h,orbit,h.choose_spec]

theorem double (f : P → P) (y : P) :
    read (tab (orbit f)) (read (tab (orbit f)) y) = f (read (tab (orbit f)) y) := by
  apply atOrbit
  simp only [read]
  split
  · exact ⟨_,rfl⟩
  · exact ⟨0,rfl⟩

def frame : Frame P where
  o := o
  pair := P.pair
  base := fun | .pair x y => read x y | _ => o
  fixZero := rfl
  inv := fun f z => FusionModel.preimage o f z
  attach := fun x t => P.pair t x
  table := fun _ _ f _ => tab (orbit f)
  allowed := fun _ => True
  start := trivial
  inverse := fun _ => trivial
  pin := fun _ => trivial
  fork := fun _ _ => trivial
  compose := fun _ _ => trivial

theorem laws : GateLaws frame where
  diff := fun e => P.noConfusion (show o = tab (orbit (frame.F 0)) from e)
  attach := fun _ _ => rfl
  gate := fun _ _ _ => rfl
  inv := fun {f} _ x => preimage_eq o f x
  double := fun i y => double (frame.F i) y

theorem rows : Rows frame.v := laws.rows
theorem separated : frame.v 0 ≠ frame.v 1 := frame.separate laws.diff
end
end FusionModel.Orbit
#print axioms FusionModel.Orbit.rows
#print axioms FusionModel.Orbit.separated
