import Compact165
import Sound165
namespace Second.Valid
open Name
variable {a : Atom → Prop} (g : Valid a)
include g in
theorem mp {p q} (r : Rule (imp p q)) : p.val a → q.val a :=
  (valImp _ _ _).mp (g r)
include g in
theorem bi {p q} (r : Rule (iffF p q)) : p.val a ↔ q.val a :=
  (valIff _ _ _).mp (g r)

def st : Setoid Name where
 r x y := a (.eq x y)
 iseqv := ⟨fun x => g (.refl x),fun h => g.mp (.sym _ _) h,
   fun h k => (valImp _ _ _).mp (g.mp (.trans _ _ _) h) k⟩
abbrev N := Quotient g.st
def num (x : Name) : g.N := Quotient.mk g.st x
theorem eq (x y) : g.num x = g.num y ↔ a (.eq x y) :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound (s:=g.st) h⟩

def model : Structure where
 N := g.N
 S := Name
 z := g.num z
 s := Quotient.lift (fun n => g.num (s n))
   (fun _ _ h => (g.eq _ _).mpr (g.mp (.cs _ _) h))
 add := Quotient.lift₂ (fun i j => g.num (add i j)) (fun x y u v h k =>
   (g.eq _ _).mpr ((valImp _ _ _).mp (g.mp (.ca x u y v) h) k))
 mul := Quotient.lift₂ (fun i j => g.num (mul i j)) (fun x y u v h k =>
   (g.eq _ _).mpr ((valImp _ _ _).mp (g.mp (.cm x u y v) h) k))
 mem := fun n X => Quotient.lift (fun i => a (.mem i X))
   (fun _ _ h => propext ((valIff _ _ _).mp (g.mp (.ce _ _ X) h))) n

def nums (v : Name) (i : Nat) := g.num (atN v i)
theorem bind (x v) : g.nums (cons x v) = push (g.num x) (g.nums v) := by
  funext i; cases i <;> rfl
theorem bindS (x v) : atN (cons x v) = push x (atN v) := funext (lookup x v)

theorem truth (p v t) : g.model.holds p (g.nums v) (atN t) ↔ a (.sat p v t) := by
  induction p generalizing v t with
  | eq i j => exact (g.eq _ _).trans (g.bi (.te i j v t)).symm
  | zero i => exact (g.eq _ _).trans (g.bi (.tz i v t)).symm
  | succ i j => exact (g.eq _ _).trans (g.bi (.ts i j v t)).symm
  | add i j k => exact (g.eq _ _).trans (g.bi (.ta i j k v t)).symm
  | mul i j k => exact (g.eq _ _).trans (g.bi (.tm i j k v t)).symm
  | mem i j => exact (g.bi (.tr i j v t)).symm
  | neg p ih => exact (not_congr (ih v t)).trans (g.bi (.tn p v t)).symm
  | and p q ip iq => exact (and_congr (ip v t) (iq v t)).trans (g.bi (.tc p q v t)).symm
  | allN p ih =>
    have h (x) := ih (cons x v) t
    simp only [bind] at h
    change (∀ x : g.N, g.model.holds p (push x (g.nums v)) (atN t)) ↔ _
    constructor
    · intro e
      exact g.mp (.nw p v t) ((h _).mp (e _))
    · intro e y
      change g.N at y
      induction y using Quotient.ind with
      | _ x => exact (h x).mpr (g.mp (.ni p v t x) e)
  | allS p ih =>
    have h (x) := ih v (cons x t)
    simp only [bindS] at h
    change (∀ x : Name, g.model.holds p (g.nums v) (push x (atN t))) ↔ _
    exact ⟨fun e => g.mp (.sw p v t) ((h _).mp (e _)),
      fun e x => (h x).mpr (g.mp (.si p v t x) e)⟩

def depth : Fm → Nat
 | .eq i j | .succ i j | .mem i j => max i j + 1
 | .zero i => i+1
 | .add i j k | .mul i j k => max (max i j) k + 1
 | .neg p | .allN p | .allS p => depth p
 | .and p q => max (depth p) (depth q)
theorem under {A : Type} {u v : Nat → A} {k} (h : ∀ i, i < k → u i = v i) (x) :
    ∀ i, i < k → push x u i = push x v i := by
  rintro (_|i) p
  · rfl
  · exact h i (by omega)
theorem localTruth (m : Structure) (p) (v w : Nat → m.N) (t s : Nat → m.S)
    (a : ∀ i, i < depth p → v i = w i) (b : ∀ i, i < depth p → t i = s i) :
    m.holds p v t ↔ m.holds p w s := by
  induction p generalizing v w t s with
  | eq i j | succ i j =>
    simp only [depth] at a
    rw [Structure.holds,Structure.holds,a i (by omega),a j (by omega)]
  | mem i j =>
    simp only [depth] at a b
    rw [Structure.holds,Structure.holds,a i (by omega),b j (by omega)]
  | zero i => rw [Structure.holds,Structure.holds,a i (Nat.lt_succ_self _)]
  | add i j k | mul i j k =>
    simp only [depth] at a
    rw [Structure.holds,Structure.holds,a i (by omega),a j (by omega),a k (by omega)]
  | neg p ih => exact not_congr (ih _ _ _ _ a b)
  | and p q ih jh =>
    simp only [depth] at a b
    exact and_congr (ih _ _ _ _ (fun i d => a i (by omega)) (fun i d => b i (by omega)))
      (jh _ _ _ _ (fun i d => a i (by omega)) (fun i d => b i (by omega)))
  | allN p ih => exact forall_congr' (fun x => ih _ _ _ _ (under a x) b)
  | allS p ih => exact forall_congr' (fun x => ih _ _ _ _ a (under b x))

theorem rep {A : Type} (f : Name → A) (onto : ∀ x, ∃ t, f t=x) (v : Nat → A) (k : Nat) :
    ∃ l, ∀ i, i < k → f (atN l i) = v i := by
  induction k generalizing v with
  | zero => exact ⟨z,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨u,h⟩ := onto (v 0)
    obtain ⟨l,e⟩ := ih (fun i => v (i+1))
    refine ⟨cons u l,?_⟩
    rintro (_|i) d
    · exact h
    · exact e i (by omega)

theorem full : g.model.Z2 where
  inhabited := ⟨z⟩
  ne := by
    intro x
    induction x using Quotient.ind with | _ x => exact fun h => g (.ne x) ((g.eq _ _).mp h)
  inj := by
    intro x y
    induction x using Quotient.ind with | _ x =>
      induction y using Quotient.ind with | _ y =>
        exact fun h => (g.eq _ _).mpr (g.mp (.inj x y) ((g.eq _ _).mp h))
  add0 := by
    intro x
    induction x using Quotient.ind with | _ x => exact (g.eq _ _).mpr (g (.a0 x))
  addS := by
    intro x y
    induction x using Quotient.ind with | _ x =>
      induction y using Quotient.ind with | _ y => exact (g.eq _ _).mpr (g (.aS x y))
  mul0 := by
    intro x
    induction x using Quotient.ind with | _ x => exact (g.eq _ _).mpr (g (.m0 x))
  mulS := by
    intro x y
    induction x using Quotient.ind with | _ x =>
      induction y using Quotient.ind with | _ y => exact (g.eq _ _).mpr (g (.mS x y))
  induction := by
    intro X base next x
    induction x using Quotient.ind with
    | _ x => exact (valImp _ _ _).mp (g.mp (.ind X x) base) ((valImp _ _ _).mpr (next (g.num (step X x))))
  comprehension := by
    intro p v t
    obtain ⟨l,e⟩ := rep g.num (fun x => Quotient.exists_rep x) v (depth p)
    obtain ⟨r,f⟩ := rep (fun x => x) (fun x => ⟨x,rfl⟩) t (depth p)
    refine ⟨spec p l r,?_⟩
    intro x
    induction x using Quotient.ind with
    | _ x =>
      have h := g.truth p (cons x l) r
      rw [bind] at h
      exact (g.bi (.cmp p l r x)).trans (h.symm.trans
        (localTruth g.model p _ _ _ _ (under (u:=g.nums l) e (g.num x)) f))
end Second.Valid

theorem Second.completeness : (¬ Second.Refuted) ↔ ∃ m : Second.Structure, m.Z2 :=
  ⟨fun n => let ⟨_,g⟩ := Second.compact n; ⟨g.model,g.full⟩,
   fun ⟨_,h⟩ => h.consistent⟩
#print axioms Second.completeness
