import SuffixRows

/- PA needs only finite branching. A dictionary samples the action on a
   finite list covering the previous reader's range, with the old point
   reserved. Structural size ensures no read ever needs that point. -/
namespace FusionModel.Dictionary
open Classical
noncomputable section

inductive P where
  | o
  | pair (t x : P)
  | tab (key : P) (book : List (P × P))
open P

def q := tab o []
def key : P → P
  | .pair _ x => x
  | .tab d _ => d
  | _ => o
def lookup (b : List (P × P)) (y : P) : P :=
  if h : ∃ z, (y,z) ∈ b then h.choose else o
def read (x y : P) : P :=
  match x with
  | .o => q
  | .pair t a => if a=y then t else o
  | .tab d b => if y=d then o else lookup b y

def keys : P → List P
  | .o => [q]
  | .pair t _ => [o,t]
  | .tab _ b => o :: b.map Prod.snd

theorem covered (x y : P) : read x y ∈ keys x := by
  cases x with
  | o => simp [read,keys]
  | pair t a => by_cases h : a=y <;> simp [read,keys,h]
  | tab d b =>
    simp only [read,keys]
    split
    · exact List.mem_cons_self
    · unfold lookup
      split
      next h => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,h.choose_spec,rfl⟩)
      · exact List.mem_cons_self

theorem outside (x : P) : x ∉ keys x := by
  cases x with
  | o => simp [keys,q]
  | pair t a =>
    simp only [keys,List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e)
    · contradiction
    · have h := congrArg sizeOf e
      rw [P.pair.sizeOf_spec] at h
      omega
  | tab d b =>
    simp only [keys,List.mem_cons,List.mem_map]
    rintro (e|⟨⟨u,w⟩,h,e⟩)
    · contradiction
    · change w = tab d b at e
      have s := List.sizeOf_lt_of_mem h
      rw [Prod.mk.sizeOf_spec,e,P.tab.sizeOf_spec] at s
      omega

theorem avoids (x y : P) : read x y ≠ x := by
  intro e
  have h := covered x y
  rw [e] at h
  exact outside x h

def entries (d : P) (f : P → P) := (keys d).map (fun x => (x,f x))
theorem returns (d : P) (f : P → P) (x) (hx : x ∈ keys d) :
    lookup (entries d f) x = f x := by
  have h : ∃ z, (x,z) ∈ entries d f := ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩⟩
  rw [lookup,dite_eq_left h]
  obtain ⟨u,_,e⟩ := List.mem_map.mp h.choose_spec
  exact (congrArg Prod.snd e).symm.trans (congrArg f (congrArg Prod.fst e))

theorem stores (d : P) (f : P → P) (y : P) :
    read (tab d (entries d f)) (read d y) = f (read d y) := by
  change (if read d y=d then o else lookup (entries d f) (read d y)) = _
  rw [ite_eq_right (avoids d y)]
  exact returns d f _ (covered d y)

def frame : Frame P where
  o := o
  pair := P.pair
  base := fun | .pair x y => read x y | _ => o
  fixZero := rfl
  inv := fun f y => FusionModel.preimage o f (key y)
  attach := fun x t => P.pair t x
  table := fun i d f _ => tab d (if i=0 then [] else entries d f)
  allowed := fun _ => True
  start := trivial
  inverse := fun _ => trivial
  pin := fun _ => trivial
  fork := fun _ _ => trivial
  compose := fun _ _ => trivial

theorem first : frame.K 0 = q := by
  change tab (frame.v 0) [] = q
  rw [frame.v0];rfl

def laws : SuffixLaws frame where
  diff := by rw [first];exact fun e => P.noConfusion (show o=q from e)
  attach := fun _ _ => rfl
  gate := fun _ _ _ => rfl
  key := key
  normal := fun _ _ => rfl
  special := fun _ => rfl
  inverse := by
    intro f _ x y h
    change f (FusionModel.preimage o f (key y)) = _
    rw [h,preimage_eq o f x]
  skip := by
    intro i
    change read (tab (frame.v i) _) (frame.v i) = o
    simp [read]
  blank := by
    intro x;rw [first]
    change read q x = o
    simp [q,read,lookup]
  store := by
    intro i hi y
    change read (tab (frame.v i) (if i=0 then [] else entries (frame.v i) (frame.F i)))
      (read (frame.v i) y) = _
    rw [ite_eq_right (Nat.ne_of_gt hi),stores]
    rfl
theorem rows : Rows frame.v := laws.rows
theorem separated : frame.v 0 ≠ frame.v 1 := frame.separate laws.diff
end
end FusionModel.Dictionary
namespace FusionModel
theorem has_valuation : HasValuation := shrink Dictionary.rows Dictionary.separated
end FusionModel
#print axioms FusionModel.Dictionary.rows
#print axioms FusionModel.has_valuation
