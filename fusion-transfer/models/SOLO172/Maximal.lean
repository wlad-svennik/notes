import RawModel
namespace RawModel
open Gate42
abbrev Pos := {n : Nat // 0 < n}
def pos (x : Nat) : Pos := if h : 0<x then ⟨x,h⟩ else ⟨1,onepos⟩
theorem pos_v (x : Pos) : pos x.val = x := dite_eq_left x.property
def pair (x y : Pos) : Pos := ⟨pn x.val y.val,posE _ _⟩
def app (a : Nat) (x : Pos) : Pos := ⟨an a x.val,posJ _ x.property⟩
def pt : Pos := ⟨1,onepos⟩
def zz : Pos := ⟨z,zpos⟩

def hp : Pos := app 0 (pair pt pt)
def vp : Pos := app 0 (pair pt hp)

structure Compatible (r : Pos → Pos → Prop) : Prop where
  equiv : Equivalence r
  map : ∀ a x y, r x y → r (app a x) (app a y)
  pairing : ∀ x y s t, r x y → r s t → r (pair x s) (pair y t)

structure Good where
  r : Pos → Pos → Prop
  laws : Compatible r
  init : ∀ x y, Rel x.val y.val → r x y
  safe : ¬ r vp hp

def grow (u v : Good) := ∀ x y, u.r x y → v.r x y
def start (n : ¬ Generated 2) : Good where
  r x y := Rel x.val y.val
  laws := {
    equiv := ⟨fun x => refl x.property,fun {a _} h => sym a.property h,
              fun {_ b c} e h => tr b.property c.property e h⟩
    map := fun a x y h => act x.property y.property h a
    pairing := fun x y s t => both x.property y.property s.property t.property }
  init := fun _ _ h => h
  safe := by
    intro h
    have all (t : Pos) : Rel vp.val t.val := by
      have g : Rel vp.val (d vp.val hp.val t.val) := lawJ 0 t.val 1 onepos
      exact joinR t.property (pass hp.property h t.val) g
    exact separated n (tr vp.property pt.property (sym vp.property (all zz)) (all pt))

def todo (i : Nat) := (pos (CountUp.unpair i).1,pos (CountUp.unpair i).2)
theorem all_todo (x y : Pos) : ∃ i, todo i = (x,y) := by
  refine ⟨CountUp.pair x.val y.val,?_⟩
  simp only [todo, CountUp.unpair_pair, pos_v]

noncomputable section
open Classical
def can (u : Good) (i : Nat) := ∃ v, grow u v ∧ v.r (todo i).1 (todo i).2
def extend (u : Good) (i : Nat) : Good := if h : can u i then h.choose else u
theorem grows (u : Good) (i : Nat) : grow u (extend u i) := by
  unfold extend
  split
  · rename_i h; exact h.choose_spec.1
  · exact fun _ _ h => h
theorem included (u : Good) (i : Nat) (e : can u i) : (extend u i).r (todo i).1 (todo i).2 := by
  rw [extend, dite_eq_left e]
  exact e.choose_spec.2

variable (n : ¬ Generated 2)
def stage : Nat → Good
  | 0 => start n
  | i+1 => extend (stage i) i
theorem chain {i j} (e : i ≤ j) : grow (stage n i) (stage n j) := by
  induction e with
  | refl => exact fun _ _ h => h
  | step _ ih => exact fun x y h => grows _ _ x y (ih x y h)

def unite (x y : Pos) := ∃ i, (stage n i).r x y
theorem compatible : Compatible (unite n) where
  equiv := by
    constructor
    · exact fun x => ⟨0,(stage n 0).laws.equiv.refl x⟩
    · rintro _ _ ⟨i,h⟩; exact ⟨i,(stage n i).laws.equiv.symm h⟩
    · rintro x y z ⟨i,h⟩ ⟨j,k⟩
      exact ⟨max i j,(stage n _).laws.equiv.trans
        (chain n (Nat.le_max_left _ _) x y h) (chain n (Nat.le_max_right _ _) y z k)⟩
  map := by
    rintro a x y ⟨i,h⟩
    exact ⟨i,(stage n i).laws.map a x y h⟩
  pairing := by
    rintro x y s t ⟨i,h⟩ ⟨j,k⟩
    exact ⟨max i j,(stage n _).laws.pairing x y s t
      (chain n (Nat.le_max_left _ _) x y h) (chain n (Nat.le_max_right _ _) s t k)⟩

def limit : Good where
  r := unite n
  laws := compatible n
  init := fun x y h => ⟨0,(stage n 0).init x y h⟩
  safe := by rintro ⟨i,h⟩; exact (stage n i).safe h

theorem maximal (v : Good) (h : grow (limit n) v) : grow v (limit n) := by
  intro x y e
  obtain ⟨i,hi⟩ := all_todo x y
  have k : can (stage n i) i := ⟨v,fun a b g => h a b ⟨i,g⟩,by rw [hi]; exact e⟩
  have q := included (stage n i) i k
  rw [hi] at q
  exact ⟨i+1,q⟩
end
#print axioms maximal
end RawModel
