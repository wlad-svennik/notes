import EndToEnd

/- A second interface uses arbitrary nested number terms and equality
   in both sorts. The set sort is an extensional family of subsets. -/
namespace Second
inductive Term
 | var (i : Nat)
 | zero
 | succ (a : Term)
 | add (a b : Term)
 | mul (a b : Term)
inductive Formula
 | eq (a b : Term)
 | mem (a : Term) (j : Nat)
 | same (i j : Nat)
 | neg (p : Formula)
 | and (p q : Formula)
 | allN (p : Formula)
 | allS (p : Formula)

namespace Structure
variable (m : Structure)
def eval (v : Nat → m.N) : Term → m.N
 | .var i => v i
 | .zero => m.z
 | .succ a => m.s (eval v a)
 | .add a b => m.add (eval v a) (eval v b)
 | .mul a b => m.mul (eval v a) (eval v b)

def sat : Formula → (Nat → m.N) → (Nat → m.S) → Prop
 | .eq a b, v, _ => m.eval v a = m.eval v b
 | .mem a j, v, t => m.mem (m.eval v a) (t j)
 | .same i j, _, t => t i = t j
 | .neg p, v, t => ¬sat p v t
 | .and p q, v, t => sat p v t ∧ sat q v t
 | .allN p, v, t => ∀ x, sat p (push x v) t
 | .allS p, v, t => ∀ X, sat p v (push X t)

def embed : Fm → Formula
 | .eq i j => .eq (.var i) (.var j)
 | .zero i => .eq (.var i) .zero
 | .succ i j => .eq (.succ (.var i)) (.var j)
 | .add i j k => .eq (.add (.var i) (.var j)) (.var k)
 | .mul i j k => .eq (.mul (.var i) (.var j)) (.var k)
 | .mem i j => .mem (.var i) j
 | .neg p => .neg (embed p)
 | .and p q => .and (embed p) (embed q)
 | .allN p => .allN (embed p)
 | .allS p => .allS (embed p)
theorem embedding (p : Fm) (v t) : m.holds p v t ↔ m.sat (embed p) v t := by
 induction p generalizing v t with
 | neg p h => exact not_congr (h _ _)
 | and p q h g => exact and_congr (h _ _) (g _ _)
 | allN p h => exact forall_congr' (fun _ => h _ _)
 | allS p h => exact forall_congr' (fun _ => h _ _)
 | _ => rfl

def Comp := ∀ p v t, ∃ X, ∀ x, m.mem x X ↔ m.sat p (push x v) t
def Extensional := ∀ X Y, (∀ n,m.mem n X ↔ m.mem n Y) → X=Y
def Schema := ∀ p v t, m.sat p (push m.z v) t →
 (∀ x, m.sat p (push x v) t → m.sat p (push (m.s x) v) t) →
 ∀ x, m.sat p (push x v) t

theorem schema (h : m.Z2) (k : m.Comp) : m.Schema := by
 intro p v t b s x
 obtain ⟨X,e⟩ := k p v t
 exact (e x).mp (h.induction X ((e _).mpr b) (fun i hi => (e _).mpr (s i ((e _).mp hi))) x)

end Structure

namespace Pres
open Ctx
variable (m : Pres)
abbrev Sets := {A : m.N → Prop // ∃ X,∀ n,A n ↔ m.mem n X}
def obj (X : m.S) : m.Sets := ⟨fun n => m.mem n X,X,fun _ => Iff.rfl⟩
theorem ontoObj (A : m.Sets) : ∃ X,m.obj X=A := by
 obtain ⟨X,e⟩ := A.property
 exact ⟨X,Subtype.ext (funext (fun i => propext (e i).symm))⟩

def view : Structure := {m.toStructure with S := m.Sets,mem := fun n A => A.val n}
theorem view_ext : m.view.Extensional :=
 fun _ _ e => Subtype.ext (funext (fun n => propext (e n)))

variable {m} {c : Ctx m}
theorem termDef (a : Term) {v : c.X → Nat → m.N}
 (h : ∀ i, Num c (fun x => v x i)) : Num c (fun x => m.view.eval (v x) a) := by
 induction a with
 | var i => exact h i
 | zero => exact fixed _ _
 | succ _ ha => exact ha.succ
 | add _ _ ha hb => exact ha.add hb
 | mul _ _ ha hb => exact ha.mul hb

theorem formulaDef (p : Formula) {v : c.X → Nat → m.N} {t : c.X → Nat → m.Sets}
 (h : ∀ i, Num c (fun x => v x i)) (k : ∀ i, SetP c (fun x => (t x i).val)) :
 Def c (fun x => m.view.sat p (v x) (t x)) := by
 induction p generalizing c with
 | eq a b => exact (termDef a h).eq (termDef b h)
 | mem a j => exact (k j).mem (termDef a h)
 | same i j =>
   refine Def.congr (p:=fun x => ∀ n,(t x i).val n ↔ (t x j).val n) ?_ ?_
   · apply allN;exact Def.iff (k i) (k j)
   · intro x
     change _ ↔ t x i=t x j
     exact ⟨m.view_ext _ _,fun e n => by rw [e]⟩
 | neg p a => exact (a h k).neg
 | and p q a b => exact (a h k).and (b h k)
 | allN p a =>
   apply allN
   apply a (c:=c.up) (v:=fun x => push x.2 (v x.1)) (t:=fun x => t x.1)
   · rintro (_|i)
     · exact fresh _
     · exact (h i).up
   · exact fun i => (k i).up
 | allS p a =>
   refine Def.congr (p:=fun x => ¬∃ X,¬m.view.sat p (v x) (push (m.obj X) (t x))) ?_ ?_
   · apply Def.neg;apply exS;apply Def.neg
     apply a (c:=c.upS) (v:=fun x => v x.1) (t:=fun x => push (m.obj x.2) (t x.1))
     · exact fun i => (h i).upS
     · rintro (_|i)
       · exact svar _ 0
       · exact (k i).pre c.dropS
   · intro x
     constructor
     · intro n A
       obtain ⟨X,rfl⟩ := m.ontoObj A
       exact Classical.byContradiction fun no => n ⟨X,no⟩
     · exact fun e ⟨X,no⟩ => no (e (m.obj X))

variable (m)
theorem view_comp : m.view.Comp := by
 intro p v t
 have h : Def m.base.up (fun x => m.view.sat p (push x.2 v) t) := by
   apply formulaDef (c:=m.base.up) (v:=fun x => push x.2 v) (t:=fun _ => t)
   · rintro (_|i)
     · exact fresh _
     · exact fixed _ _
   · intro i
     obtain ⟨X,e⟩ := (show m.Sets from t i).property
     obtain ⟨j,k⟩ := m.base.up.sc X
     refine Def.congr (m.base.up.svar j) ?_
     intro x
     change m.mem x.2 (m.base.up.s x.1 j) ↔ _
     rw [k]
     exact (e _).symm
 obtain ⟨X,e⟩ := Ctx.realize (c:=m.base) (p:=fun _ a => m.view.sat p (push a v) t) h ()
 exact ⟨m.obj X,fun i => (e i).symm⟩

theorem view_ok : m.view.Z2 where
 inhabited := ⟨m.obj (m.sets 0)⟩
 ne := m.ok.ne
 inj := m.ok.inj
 add0 := m.ok.add0
 addS := m.ok.addS
 mul0 := m.ok.mul0
 mulS := m.ok.mulS
 induction := by
   intro A
   obtain ⟨X,rfl⟩ := m.ontoObj A
   exact m.ok.induction X
 comprehension := by
   intro p v t
   obtain ⟨X,e⟩ := m.view_comp (Structure.embed p) v t
   exact ⟨X,fun i => (e i).trans (m.view.embedding _ _ _).symm⟩
end Pres
end Second

open NFCS.Binary in
theorem Z155.nonhalting_iff_extensional :
 (¬ Halts compact ⟨0,0,0⟩) ↔
 ∃ m : Second.Structure, m.Z2 ∧ m.Extensional ∧ m.Comp ∧ m.Schema := by
 constructor
 · intro h
   obtain ⟨m⟩ := Second.countable_of_con (Z155.nonhalting_iff_consistent.mp h)
   exact ⟨m.view,m.view_ok,m.view_ext,m.view_comp,m.view.schema m.view_ok m.view_comp⟩
 · exact fun ⟨m,h,_⟩ => Z155.nonhalting_iff_model.mpr ⟨m,h⟩
#print axioms Z155.nonhalting_iff_extensional
