import ZFAxioms
import Collapse150
namespace Fusion.Collapse
noncomputable section
open Classical

theorem at_mem (x : V) (i : ix x) : mem (elt x i) x :=
  (members _ _).mpr ⟨i,rfl⟩

def empty : V := sup Empty Empty.elim
theorem empty_spec (x) : ¬ mem x empty := by
  intro h
  obtain ⟨i,_⟩ := mem_sup _ |>.mp h
  exact Empty.elim i

theorem pairing (a b : V) : ∃ w, ∀ t, mem t w ↔ t=a ∨ t=b := by
  refine ⟨sup Bool (fun i => if i then a else b),fun t => ?_⟩
  rw [mem_sup]
  constructor
  · rintro ⟨i,h⟩;cases i
    · exact .inr h
    · exact .inl h
  · rintro (h|h)
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩

theorem unionSet (a : V) : ∃ w, ∀ t, mem t w ↔ ∃ x, mem x a ∧ mem t x := by
  refine ⟨sup (Σ i, ix (elt a i)) (fun j => elt (elt a j.1) j.2),fun t => ?_⟩
  rw [mem_sup]
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,at_mem a i,at_mem _ j⟩
  · rintro ⟨x,h,e⟩
    obtain ⟨i,rfl⟩ := (members _ _).mp h
    obtain ⟨j,f⟩ := (members _ _).mp e
    exact ⟨⟨i,j⟩,f⟩

def part (a : V) (p : ix a → Prop) := sup (Subtype p) (fun i => elt a i.val)
theorem mem_part {a : V} {p : ix a → Prop} (t) :
    mem t (part a p) ↔ ∃ i, p i ∧ t = elt a i := by
  rw [part,mem_sup]
  exact ⟨fun ⟨i,e⟩ => ⟨i.val,i.property,e⟩,fun ⟨i,h,e⟩ => ⟨⟨i,h⟩,e⟩⟩
theorem separation (a : V) (p : V → Prop) :
    ∃ w, ∀ t, mem t w ↔ mem t a ∧ p t := by
  refine ⟨part a (fun i => p (elt a i)),fun t => ?_⟩
  rw [mem_part]
  constructor
  · rintro ⟨i,h,rfl⟩;exact ⟨at_mem a i,h⟩
  · rintro ⟨h,g⟩
    obtain ⟨i,rfl⟩ := (members _ _).mp h
    exact ⟨i,g,rfl⟩

theorem powerSet (a : V) : ∃ w, ∀ x, mem x w ↔ ∀ t, mem t x → mem t a := by
  refine ⟨sup (ix a → Prop) (part a),fun x => ?_⟩
  rw [mem_sup]
  constructor
  · rintro ⟨p,rfl⟩ t h
    obtain ⟨i,_,rfl⟩ := (mem_part _).mp h
    exact at_mem a i
  · intro sub
    refine ⟨fun i => mem (elt a i) x,ext _ _ ?_⟩
    intro t
    rw [mem_part]
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := (members _ _).mp (sub t h)
      exact ⟨i,h,rfl⟩
    · rintro ⟨i,h,rfl⟩; exact h

def succ (x : V) : V := sup (Option (ix x)) (fun | none => x | some i => elt x i)
theorem succ_spec (x t : V) : mem t (succ x) ↔ mem t x ∨ t=x := by
  rw [succ,mem_sup]
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | none => exact .inr rfl
    | some i => exact .inl (at_mem _ _)
  · rintro (h|h)
    · obtain ⟨i,rfl⟩ := (members _ _).mp h
      exact ⟨some i,rfl⟩
    · exact ⟨none,h⟩
def finite : Nat → V
  | 0 => empty
  | n+1 => succ (finite n)

theorem infinity : ∃ w, (∃ z, mem z w ∧ ∀ x, ¬ mem x z) ∧
    ∀ x, mem x w → ∃ y, mem y w ∧ ∀ t, mem t y ↔ mem t x ∨ t=x := by
  refine ⟨sup Nat finite,⟨empty,(mem_sup _).mpr ⟨0,rfl⟩,empty_spec⟩,?_⟩
  intro x h
  obtain ⟨i,rfl⟩ := (mem_sup _).mp h
  exact ⟨_,(mem_sup _).mpr ⟨i+1,rfl⟩,succ_spec _⟩

theorem foundation (a : V) (h : ∃ x, mem x a) :
    ∃ x, mem x a ∧ ∀ y, mem y x → ¬ mem y a := by
  apply Classical.byContradiction
  intro no
  have disj (x) : ¬ mem x a := by
    apply inductionV (fun t => ¬ mem t a) _ x
    intro t ih h
    exact no ⟨t,h,ih⟩
  exact disj _ h.choose_spec

theorem replace (a : V) (p : V → V → Prop)
    (fn : ∀ x, mem x a → ∀ y z, (p x y ∧ p x z) → y=z) :
    ∃ w, ∀ y, mem y w ↔ ∃ x, mem x a ∧ p x y := by
  let J := {i : ix a // ∃ y, p (elt a i) y}
  refine ⟨sup J (fun i => i.property.choose),fun y => ?_⟩
  rw [mem_sup]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,at_mem a i.val,i.property.choose_spec⟩
  · rintro ⟨x,e,q⟩
    obtain ⟨i,rfl⟩ := (members _ _).mp e
    let j : J := ⟨i,⟨y,q⟩⟩
    exact ⟨j,fn _ (at_mem a i) _ _ ⟨q,j.property.choose_spec⟩⟩

theorem model : ZF150.Laws mem where
  ext := ext
  empty := ⟨empty,empty_spec⟩
  pair := pairing
  union := unionSet
  power := powerSet
  infinity := infinity
  foundation := foundation
  separation a p ρ := separation a (fun x => ZF150.holds mem (ZF150.push x ρ) p)
  replacement a p ρ := replace a (fun x y => ZF150.holds mem (ZF150.push y (ZF150.push x ρ)) p)

#print axioms model
end
end Fusion.Collapse
