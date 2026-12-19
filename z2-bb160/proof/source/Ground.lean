import Language
import Cursor
/-!
A finitary Herbrand presentation. A ground name can denote a number, a
set, or a list of arguments. Only its requested component is ever read.
The witness names are Skolem symbols, not internal choice functions.
-/
namespace Second
inductive Name
 | z
 | s (x : Name)
 | add (x y : Name)
 | mul (x y : Name)
 | step (X x : Name)
 | cons (x l : Name)
 | spec (p : Fm) (v t : Name)
 | badN (p : Fm) (v t : Name)
 | badS (p : Fm) (v t : Name)
 deriving DecidableEq
open Name
def atN : Name → Nat → Name
 | cons x _, 0 => x
 | cons _ l, i+1 => atN l i
 | _, _ => z
theorem lookup (x l i) : atN (cons x l) i = push x (atN l) i := by cases i <;> rfl

inductive Atom
 | eq (a b : Name)
 | mem (a b : Name)
 | sat (p : Fm) (v t : Name)
 deriving DecidableEq
inductive PropFm
 | at' (a : Atom)
 | neg (p : PropFm)
 | and (p q : PropFm)
 deriving DecidableEq

def PropFm.val (a : Atom → Prop) : PropFm → Prop
 | .at' x => a x
 | .neg p => ¬ val a p
 | .and p q => val a p ∧ val a q

def eqn (x y : Name) := PropFm.at' (.eq x y)
def member (x y : Name) := PropFm.at' (.mem x y)
def sat (p : Fm) (v t : Name) := PropFm.at' (.sat p v t)
def imp (p q : PropFm) := (p.and q.neg).neg
def iffF (p q : PropFm) := (imp p q).and (imp q p)

@[simp] theorem valImp (a p q) : (imp p q).val a ↔ (p.val a → q.val a) := by
  simp [imp,PropFm.val]
@[simp] theorem valIff (a p q) : (iffF p q).val a ↔ (p.val a ↔ q.val a) := by
  simp only [iffF,PropFm.val,valImp,iff_iff_implies_and_implies]

/-- Each constructor describes one finite ground axiom instance. -/
inductive Rule : PropFm → Prop
 | refl (x) : Rule (eqn x x)
 | sym (x y) : Rule (imp (eqn x y) (eqn y x))
 | trans (x y z') : Rule (imp (eqn x y) (imp (eqn y z') (eqn x z')))
 | cs (x y) : Rule (imp (eqn x y) (eqn (s x) (s y)))
 | ca (x y u v) : Rule (imp (eqn x y) (imp (eqn u v) (eqn (add x u) (add y v))))
 | cm (x y u v) : Rule (imp (eqn x y) (imp (eqn u v) (eqn (mul x u) (mul y v))))
 | ce (x y X) : Rule (imp (eqn x y) (iffF (member x X) (member y X)))
 | ne (n) : Rule (eqn (s n) z).neg
 | inj (x y) : Rule (imp (eqn (s x) (s y)) (eqn x y))
 | a0 (x) : Rule (eqn (add x z) x)
 | aS (x y) : Rule (eqn (add x (s y)) (s (add x y)))
 | m0 (x) : Rule (eqn (mul x z) z)
 | mS (x y) : Rule (eqn (mul x (s y)) (add (mul x y) x))
 | ind (X x) : Rule (imp (member z X)
     (imp (imp (member (step X x) X) (member (s (step X x)) X)) (member x X)))
 | cmp (p v t x) : Rule (iffF (member x (spec p v t)) (sat p (cons x v) t))
 | te (i j v t) : Rule (iffF (sat (.eq i j) v t) (eqn (atN v i) (atN v j)))
 | tz (i v t) : Rule (iffF (sat (.zero i) v t) (eqn (atN v i) z))
 | ts (i j v t) : Rule (iffF (sat (.succ i j) v t) (eqn (s (atN v i)) (atN v j)))
 | ta (i j k v t) : Rule (iffF (sat (.add i j k) v t) (eqn (add (atN v i) (atN v j)) (atN v k)))
 | tm (i j k v t) : Rule (iffF (sat (.mul i j k) v t) (eqn (mul (atN v i) (atN v j)) (atN v k)))
 | tr (i j v t) : Rule (iffF (sat (.mem i j) v t) (member (atN v i) (atN t j)))
 | tn (p v t) : Rule (iffF (sat (.neg p) v t) (sat p v t).neg)
 | tc (p q v t) : Rule (iffF (sat (.and p q) v t) ((sat p v t).and (sat q v t)))
 | ni (p v t x) : Rule (imp (sat (.allN p) v t) (sat p (cons x v) t))
 | nw (p v t) : Rule (imp (sat p (cons (badN p v t) v) t) (sat (.allN p) v t))
 | si (p v t X) : Rule (imp (sat (.allS p) v t) (sat p v (cons X t)))
 | sw (p v t) : Rule (imp (sat p v (cons (badS p v t) t)) (sat (.allS p) v t))

/-- A refutation is a finite unsatisfiable list of ground instances.
    Only the finitely many propositional letters on the list need be checked. -/
def Refuted : Prop := ∃ l : List PropFm, (∀ p ∈ l, Rule p) ∧ ¬ ∃ a, ∀ p ∈ l, p.val a
def Valid (a : Atom → Prop) : Prop := ∀ ⦃p⦄, Rule p → p.val a

theorem not_refuted {a} (h : Valid a) : ¬Refuted := by
  rintro ⟨l,r,n⟩
  exact n ⟨a,fun p hp => h (r p hp)⟩

namespace Encoding
open CountUp (pair unpair_pair)
@[simp] theorem samePair (a b c d) : pair a b = pair c d ↔ a=c ∧ b=d := by
  constructor
  · intro e
    have f := congrArg CountUp.unpair e
    simpa only [unpair_pair,Prod.mk.injEq] using f
  · rintro ⟨rfl,rfl⟩; rfl
def form : Fm → Nat
 | .eq i j => pair 0 (pair i j)
 | .zero i => pair 1 i
 | .succ i j => pair 2 (pair i j)
 | .add i j k => pair 3 (pair i (pair j k))
 | .mul i j k => pair 4 (pair i (pair j k))
 | .mem i j => pair 5 (pair i j)
 | .neg p => pair 6 (form p)
 | .and p q => pair 7 (pair (form p) (form q))
 | .allN p => pair 8 (form p)
 | .allS p => pair 9 (form p)
set_option maxHeartbeats 4000000
@[simp] theorem formEq (x y) : form x = form y ↔ x=y := by
  induction x generalizing y <;> cases y <;> simp_all [form]
def name : Name → Nat
 | .z => pair 0 0
 | .s x => pair 1 (name x)
 | .add x y => pair 2 (pair (name x) (name y))
 | .mul x y => pair 3 (pair (name x) (name y))
 | .step x y => pair 4 (pair (name x) (name y))
 | .cons x y => pair 5 (pair (name x) (name y))
 | .spec p x y => pair 6 (pair (form p) (pair (name x) (name y)))
 | .badN p x y => pair 7 (pair (form p) (pair (name x) (name y)))
 | .badS p x y => pair 8 (pair (form p) (pair (name x) (name y)))
@[simp] theorem nameEq (x y) : name x = name y ↔ x=y := by
  induction x generalizing y <;> cases y <;> simp_all [name]
def atom : Atom → Nat
 | .eq i j => pair 0 (pair (name i) (name j))
 | .mem i j => pair 1 (pair (name i) (name j))
 | .sat p i j => pair 2 (pair (form p) (pair (name i) (name j)))
theorem atomEq (x y) : atom x = atom y ↔ x=y := by
  cases x <;> cases y <;> simp [atom]
end Encoding
end Second
