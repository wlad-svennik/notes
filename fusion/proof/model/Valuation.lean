import Common

/- A converse interface on the eight raw rows. No actions, congruence,
   quotient, or proof objects appear in the obligations on a valuation.
   The right-zero restriction makes the initial quotient itself a model,
   without assuming the prefix action at a zero parameter. -/
namespace FusionModel
open FusionSequents CountUp Gate42 NFCS.Binary
universe u
variable {X : Type u}

def TrueAt (v : Nat → X) (a : Atom) :=
  v a.1 = v a.2 ∧ (a.2 = 0 → a.1 = 0)
def Valid (v : Nat → X) (Γ : List Atom) (a : Atom) :=
  (∀ b, b ∈ Γ → TrueAt v b) → TrueAt v a
def Rows (v : Nat → X) :=
  ∀ a b c, 0<c → ∀ Γ r, encode Γ r ∈ kept a b c → Valid v Γ r

theorem validProof {v : Nat → X} (h : Rows v) {Γ a} (d : Proves Γ a) : Valid v Γ a := by
  induction d with
  | start => exact fun _ => ⟨rfl,id⟩
  | row x y z i Δ r j => exact h x y z i Δ r j
  | popwip _ _ p rest =>
    intro g
    apply rest
    intro b i
    rcases List.mem_cons.mp i with rfl|e
    · exact p (by simp)
    · exact g b e

theorem rows_nonhalt {v : Nat → X} (h : Rows v) (ne : v 0 ≠ v 1) :
    ¬ Halts compact ⟨0,0,0⟩ :=
  fun e => ne (validProof h (blank_popwip.mp e) (by simp)).1

private def Good (n : Nat) := ∃ Γ x y, encode Γ (x,y) = n ∧ 0<y
private theorem close {x y} (h : 0<y) : Good (I x y) := ⟨[],x,y,rfl,h⟩
private theorem addPrem {a b n} (h : Good n) : Good (E (I a b) n) := by
  obtain ⟨Γ,x,y,rfl,p⟩ := h
  exact ⟨(a,b)::Γ,x,y,rfl,p⟩
private theorem ipL {x y} (h : 0<x) : 0<I x y := Points.argPos y h
private theorem ipR {x y} (h : 0<y) : 0<I x y := Points.apPos h x
private theorem ep {x y} : 0<E x y := Nat.succ_pos _

local macro "row_shape" : tactic => `(tactic|
  with_reducible
    repeat' first | assumption | exact ep | apply addPrem | apply close |
      solve | apply ipL;exact ep | apply ipR;exact ep | apply ipR;assumption |
        apply ipL;apply ipR;assumption | apply ipR;apply ipR;assumption |
        apply ipL;apply ipL;exact ep | apply ipR;apply ipL;exact ep)

/-- Each emitted row has positive right name in the conclusion. -/
private theorem positive {a b c n} (hc : 0<c) (h : n ∈ kept a b c) : Good n := by
  unfold kept at h
  split at h <;> simp only [chunk,List.mem_cons,List.not_mem_nil,or_false,
      rRow1,rRow2,rRow3,rRow4,rRow5,rRow6,rLast,rP] at h
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals row_shape
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals row_shape

private theorem last_unique {Γ Δ a b} (e : encode Γ a = encode Δ b) : a=b := by
  induction Γ generalizing Δ with
  | nil =>
    cases Δ with
    | nil =>
      have t := congrArg unpair (show pair a.2 a.1 = pair b.2 b.1 by
        unfold encode atom I at e; omega)
      rw [unpair_pair,unpair_pair] at t
      exact Prod.ext (congrArg Prod.snd t) (congrArg Prod.fst t)
    | cons => simp only [encode,atom,E,I] at e;omega
  | cons p Γ ih =>
    cases Δ with
    | nil => simp only [encode,atom,E,I] at e;omega
    | cons q Δ =>
      have t := congrArg unpair (show pair (encode Γ a) (atom p) =
          pair (encode Δ b) (atom q) by
        rw [encode,encode] at e;unfold E I at e;omega)
      rw [unpair_pair,unpair_pair] at t
      exact ih (congrArg Prod.fst t)

/-- A realization using plain equality as in the paper also suffices.
    Every actual row conclusion automatically passes the right-zero check. -/
theorem of_equality {v : Nat → X}
    (h : ∀ a b c, 0<c → ∀ Γ r, encode Γ r ∈ kept a b c →
      (∀ p : Atom, p ∈ Γ → v p.1 = v p.2) → v r.1 = v r.2) : Rows v := by
  intro a b c hc Γ r member g
  obtain ⟨Δ,x,y,e,i⟩ := positive hc member
  have hr := last_unique e
  subst r
  exact ⟨h a b c hc Γ _ member (fun p k => (g p k).1),fun q => (Nat.ne_of_gt i q).elim⟩

open Points in
theorem canonicalFact (p : Atom) (valid : TrueAt pt p) : Proves [] p := by
  obtain ⟨u,v⟩ := p
  change pt u = pt v ∧ (v=0 → u=0) at valid
  by_cases hv : v=0
  · rw [valid.2 hv,hv];exact .start
  have pos : 0<v := Nat.pos_of_ne_zero hv
  have t := exactRep valid.1
  rw [repEq pos] at t
  exact (fact (u,v)).mp (transPos (repPos u) pos (repRel u) t)

open Points in
theorem canonical : Rows pt := by
  intro a b c hc Γ r member g
  obtain ⟨Δ,x,y,e,i⟩ := positive hc member
  have hr := last_unique e
  subst r
  suffices d : Proves [] (x,y) from
    ⟨same ((fact (x,y)).mpr d) i,fun h => (Nat.ne_of_gt i h).elim⟩
  have row := Proves.row a b c hc Γ (x,y) member
  clear member e
  induction Γ with
  | nil => exact row
  | cons p Γ ih =>
    have valid := g p List.mem_cons_self
    have base := canonicalFact p valid
    exact ih (fun j h => g j (List.mem_cons_of_mem _ h)) (.popwip base row)

/-- Exact characterisation, including when the right name is zero. -/
theorem guarded_iff (p : Atom) : Proves [] p ↔ TrueAt Points.pt p :=
  ⟨fun d => validProof canonical d (by simp),canonicalFact p⟩

/-- Every row valuation factors through the first point quotient. -/
theorem factor {v : Nat → X} (h : Rows v) :
    ∃ f : Points.Point → X, ∀ n, f (Points.pt n) = v n := by
  have eq {i j} (r : Points.Related i j) : v i = v j :=
    (validProof h ((fact (i,j)).mp r) (by simp)).1
  refine ⟨Quotient.lift v ?_,fun _ => rfl⟩
  intro i j e
  exact (eq (Points.repRel i)).trans ((eq (Points.exactRep (Quotient.sound e))).trans
    (eq (Points.repRel j)).symm)

def HasValuation := ∃ X : Type, ∃ v : Nat → X, Rows v ∧ v 0 ≠ v 1

theorem valuation_iff : (¬ Halts compact ⟨0,0,0⟩) ↔ HasValuation :=
  ⟨fun h => ⟨Points.Point,Points.pt,canonical,mt Points.literal_halts.mpr h⟩,
   by rintro ⟨_,_,h,n⟩;exact rows_nonhalt h n⟩

/-- The interface discharged by consistency_valuation in each Converse module. -/
theorem converse_criterion {Bot : Prop} (forward : Bot → Halts compact ⟨0,0,0⟩) :
    (Halts compact ⟨0,0,0⟩ ↔ Bot) ↔ (¬Bot → HasValuation) := by
  constructor
  · exact fun h n => valuation_iff.mp (mt h.mp n)
  · exact fun f => ⟨fun h => Classical.byContradiction fun n => valuation_iff.mpr (f n) h,forward⟩

end FusionModel
#print axioms FusionModel.guarded_iff
#print axioms FusionModel.of_equality
#print axioms FusionModel.factor
#print axioms FusionModel.valuation_iff
