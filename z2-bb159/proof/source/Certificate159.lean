import EndToEnd

/- Explicit finite proof objects. No evaluation of Lean propositions
   or quantified assignments occurs inside the Boolean checker. -/
namespace Second
open Name

inductive Instance
 | refl (x : Name)
 | sym (x : Name) (y : Name)
 | trans (x : Name) (y : Name) (z' : Name)
 | cs (x : Name) (y : Name)
 | ca (x : Name) (y : Name) (u : Name) (v : Name)
 | cm (x : Name) (y : Name) (u : Name) (v : Name)
 | ce (x : Name) (y : Name) (X : Name)
 | ne (n : Name)
 | inj (x : Name) (y : Name)
 | a0 (x : Name)
 | aS (x : Name) (y : Name)
 | m0 (x : Name)
 | mS (x : Name) (y : Name)
 | ind (X : Name) (x : Name)
 | cmp (p : Fm) (v : Name) (t : Name) (x : Name)
 | te (i : Nat) (j : Nat) (v : Name) (t : Name)
 | tz (i : Nat) (v : Name) (t : Name)
 | ts (i : Nat) (j : Nat) (v : Name) (t : Name)
 | ta (i : Nat) (j : Nat) (k : Nat) (v : Name) (t : Name)
 | tm (i : Nat) (j : Nat) (k : Nat) (v : Name) (t : Name)
 | tr (i : Nat) (j : Nat) (v : Name) (t : Name)
 | tn (p : Fm) (v : Name) (t : Name)
 | tc (p : Fm) (q : Fm) (v : Name) (t : Name)
 | ni (p : Fm) (v : Name) (t : Name) (x : Name)
 | nw (p : Fm) (v : Name) (t : Name)
 | si (p : Fm) (v : Name) (t : Name) (X : Name)
 | sw (p : Fm) (v : Name) (t : Name)

def Instance.form : Instance → PropFm
 | .refl x => (eqn x x)
 | .sym x y => (imp (eqn x y) (eqn y x))
 | .trans x y z' => (imp (eqn x y) (imp (eqn y z') (eqn x z')))
 | .cs x y => (imp (eqn x y) (eqn (s x) (s y)))
 | .ca x y u v => (imp (eqn x y) (imp (eqn u v) (eqn (add x u) (add y v))))
 | .cm x y u v => (imp (eqn x y) (imp (eqn u v) (eqn (mul x u) (mul y v))))
 | .ce x y X => (imp (eqn x y) (iffF (member x X) (member y X)))
 | .ne n => (eqn (s n) z).neg
 | .inj x y => (imp (eqn (s x) (s y)) (eqn x y))
 | .a0 x => (eqn (add x z) x)
 | .aS x y => (eqn (add x (s y)) (s (add x y)))
 | .m0 x => (eqn (mul x z) z)
 | .mS x y => (eqn (mul x (s y)) (add (mul x y) x))
 | .ind X x => (imp (member z X)
     (imp (imp (member (step X x) X) (member (s (step X x)) X)) (member x X)))
 | .cmp p v t x => (iffF (member x (spec p v t)) (sat p (cons x v) t))
 | .te i j v t => (iffF (sat (.eq i j) v t) (eqn (atN v i) (atN v j)))
 | .tz i v t => (iffF (sat (.zero i) v t) (eqn (atN v i) z))
 | .ts i j v t => (iffF (sat (.succ i j) v t) (eqn (s (atN v i)) (atN v j)))
 | .ta i j k v t => (iffF (sat (.add i j k) v t) (eqn (add (atN v i) (atN v j)) (atN v k)))
 | .tm i j k v t => (iffF (sat (.mul i j k) v t) (eqn (mul (atN v i) (atN v j)) (atN v k)))
 | .tr i j v t => (iffF (sat (.mem i j) v t) (member (atN v i) (atN t j)))
 | .tn p v t => (iffF (sat (.neg p) v t) (sat p v t).neg)
 | .tc p q v t => (iffF (sat (.and p q) v t) ((sat p v t).and (sat q v t)))
 | .ni p v t x => (imp (sat (.allN p) v t) (sat p (cons x v) t))
 | .nw p v t => (imp (sat p (cons (badN p v t) v) t) (sat (.allN p) v t))
 | .si p v t X => (imp (sat (.allS p) v t) (sat p v (cons X t)))
 | .sw p v t => (imp (sat p v (cons (badS p v t) t)) (sat (.allS p) v t))

theorem Instance.valid (i : Instance) : Rule i.form := by
 cases i with
 | refl x => exact .refl x
 | sym x y => exact .sym x y
 | trans x y z' => exact .trans x y z'
 | cs x y => exact .cs x y
 | ca x y u v => exact .ca x y u v
 | cm x y u v => exact .cm x y u v
 | ce x y X => exact .ce x y X
 | ne n => exact .ne n
 | inj x y => exact .inj x y
 | a0 x => exact .a0 x
 | aS x y => exact .aS x y
 | m0 x => exact .m0 x
 | mS x y => exact .mS x y
 | ind X x => exact .ind X x
 | cmp p v t x => exact .cmp p v t x
 | te i j v t => exact .te i j v t
 | tz i v t => exact .tz i v t
 | ts i j v t => exact .ts i j v t
 | ta i j k v t => exact .ta i j k v t
 | tm i j k v t => exact .tm i j k v t
 | tr i j v t => exact .tr i j v t
 | tn p v t => exact .tn p v t
 | tc p q v t => exact .tc p q v t
 | ni p v t x => exact .ni p v t x
 | nw p v t => exact .nw p v t
 | si p v t X => exact .si p v t X
 | sw p v t => exact .sw p v t

theorem instance_of_rule {p} (h : Rule p) : ∃ i : Instance, i.form=p := by
 cases h with
 | refl x => exact ⟨.refl x ,rfl⟩
 | sym x y => exact ⟨.sym x y ,rfl⟩
 | trans x y z' => exact ⟨.trans x y z' ,rfl⟩
 | cs x y => exact ⟨.cs x y ,rfl⟩
 | ca x y u v => exact ⟨.ca x y u v ,rfl⟩
 | cm x y u v => exact ⟨.cm x y u v ,rfl⟩
 | ce x y X => exact ⟨.ce x y X ,rfl⟩
 | ne n => exact ⟨.ne n ,rfl⟩
 | inj x y => exact ⟨.inj x y ,rfl⟩
 | a0 x => exact ⟨.a0 x ,rfl⟩
 | aS x y => exact ⟨.aS x y ,rfl⟩
 | m0 x => exact ⟨.m0 x ,rfl⟩
 | mS x y => exact ⟨.mS x y ,rfl⟩
 | ind X x => exact ⟨.ind X x ,rfl⟩
 | cmp p v t x => exact ⟨.cmp p v t x ,rfl⟩
 | te i j v t => exact ⟨.te i j v t ,rfl⟩
 | tz i v t => exact ⟨.tz i v t ,rfl⟩
 | ts i j v t => exact ⟨.ts i j v t ,rfl⟩
 | ta i j k v t => exact ⟨.ta i j k v t ,rfl⟩
 | tm i j k v t => exact ⟨.tm i j k v t ,rfl⟩
 | tr i j v t => exact ⟨.tr i j v t ,rfl⟩
 | tn p v t => exact ⟨.tn p v t ,rfl⟩
 | tc p q v t => exact ⟨.tc p q v t ,rfl⟩
 | ni p v t x => exact ⟨.ni p v t x ,rfl⟩
 | nw p v t => exact ⟨.nw p v t ,rfl⟩
 | si p v t X => exact ⟨.si p v t X ,rfl⟩
 | sw p v t => exact ⟨.sw p v t ,rfl⟩

def PropFm.letters : PropFm → List Atom
 | .at' x => [x]
 | .neg p => p.letters
 | .and p q => p.letters ++ q.letters

def PropFm.test (s : List Atom) : PropFm → Bool
 | .at' a => decide (a ∈ s)
 | .neg p => !(p.test s)
 | .and p q => p.test s && q.test s

theorem test_correct (s : List Atom) (p : PropFm) (a : Atom → Prop)
 (h : ∀ x ∈ p.letters, x ∈ s ↔ a x) : p.test s = true ↔ p.val a := by
 induction p with
 | at' x => simpa only [PropFm.test,decide_eq_true_eq,PropFm.val] using h x List.mem_cons_self
 | neg p k => simp [PropFm.val,PropFm.test,←k h]
 | and p q k l =>
   rw [PropFm.test,PropFm.val,Bool.and_eq_true]
   exact and_congr (k (fun x hx => h x (List.mem_append_left _ hx)))
     (l (fun x hx => h x (List.mem_append_right _ hx)))

def choices : List Atom → List (List Atom)
 | [] => [[]]
 | x::l => choices l ++ (choices l).map (List.cons x)
theorem includes (l : List Atom) (p : Atom → Bool) : l.filter p ∈ choices l := by
 induction l with
 | nil => exact List.mem_cons_self
 | cons x l h =>
   rw [choices,List.filter_cons]
   split
   · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)
   · exact List.mem_append_left _ h

def check (d : List Instance) : Bool :=
 let l := d.map Instance.form
 !((choices (l.flatMap PropFm.letters)).any (fun s => l.all (PropFm.test s)))

theorem check_correct (d : List Instance) : check d = true ↔
    ¬ ∃ a, ∀ p ∈ d.map Instance.form, PropFm.val a p := by
 classical
 let l := d.map Instance.form
 let u := l.flatMap PropFm.letters
 change (!(choices u).any (fun s => l.all (PropFm.test s))) = true ↔ _
 rw [Bool.not_eq_true', ←Bool.not_eq_true, List.any_eq_true]
 apply not_congr
 constructor
 · rintro ⟨s,_,h⟩
   exact ⟨fun x => x ∈ s,fun p e => (test_correct s p _ (fun _ _ => Iff.rfl)).mp
     (List.all_eq_true.mp h p e)⟩
 · rintro ⟨a,h⟩
   let p := fun x => decide (a x)
   refine ⟨u.filter p,includes u p,List.all_eq_true.mpr ?_⟩
   intro q e
   apply (test_correct _ q a _).mpr (h q e)
   intro x g
   have v : x ∈ u := List.mem_flatMap.mpr ⟨q,e,g⟩
   simp [p,v]

theorem lift_list (l : List PropFm) (h : ∀ p ∈ l, Rule p) :
    ∃ d : List Instance, d.map Instance.form = l := by
 induction l with
 | nil => exact ⟨[],rfl⟩
 | cons p l k =>
   obtain ⟨i,rfl⟩ := instance_of_rule (h p List.mem_cons_self)
   obtain ⟨d,rfl⟩ := k (fun q a => h q (List.mem_cons_of_mem _ a))
   exact ⟨i::d,rfl⟩
theorem finite_check : Refuted ↔ ∃ d : List Instance, check d = true := by
 constructor
 · rintro ⟨l,h,b⟩
   obtain ⟨d,rfl⟩ := lift_list l h
   exact ⟨d,(check_correct d).mpr b⟩
 · rintro ⟨d,h⟩
   refine ⟨_,?_,(check_correct d).mp h⟩
   intro p e
   obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
   exact i.valid
end Second

open NFCS.Binary in
theorem Z159.halts_iff_certificate :
    Halts compact ⟨0,0,0⟩ ↔ ∃ d : List Second.Instance, Second.check d = true :=
  Z159.halts_iff_refuted.trans Second.finite_check

#print axioms Z159.halts_iff_certificate
