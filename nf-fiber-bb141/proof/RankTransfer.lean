import RankReady

/-! An AX loads the first rank-zero row directly into cache. Its F
instances cannot be promoted. We compile them using two positive-rank F
instances and X, transporting a common witness for equalities starting
at zero through their original derivations. -/
namespace RankField.Transfer
open CountUp (I E)
open Gate42 (rF rD rK rX rL rG Generated)
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def Atom (a b : Nat) : Prop := Built (I a b) ∧
    (a=0 → ∃ z, 0<z ∧ Built (I z 0) ∧ Built (I z b))

inductive Valid : Nat → Prop
  | atom {a b : Nat} : Atom a b → Valid (I a b)
  | arrow {a b c : Nat} : (Atom a b → Valid c) → Valid (E (I a b) c)

theorem asAtom {a b : Nat} (f : Valid (I a b)) : Atom a b := by
  generalize e : I a b = n at f
  cases f with
  | @atom x y g =>
    have p := (Cascade.unI a b).1
    have q := (Cascade.unI a b).2.1
    rw [e,(Cascade.unI x y).1] at p
    rw [e,(Cascade.unI x y).2.1] at q
    subst a;subst b
    exact g
  | @arrow x y z g =>
    have p := (Cascade.unI a b).2.2
    rw [e] at p
    have := (Cascade.unE (I x y) z).2.2
    omega

theorem Valid.det {a b : Nat} (f : Valid (E a b)) (g : Valid a) : Valid b := by
  generalize e : E a b = n at f
  cases f with
  | @atom x y q =>
    have p := (Cascade.unE a b).2.2
    rw [e] at p
    have := (Cascade.unI x y).2.2
    omega
  | @arrow x y z v =>
    have p := (Cascade.unE a b).1
    have q := (Cascade.unE a b).2.1
    rw [e,(Cascade.unE (I x y) z).1] at p
    rw [e,(Cascade.unE (I x y) z).2.1] at q
    subst a;subst b
    exact v (asAtom g)

theorem pos {a b} (p : 0<a) (v : Built (I a b)) : Valid (I a b) :=
  .atom ⟨v,fun h => (Nat.ne_of_gt p h).elim⟩

theorem gtL {x y : Nat} (h : 0<x) : 0<I x y := by
  have := CountUp.le_left x y;omega

theorem gtR {x y : Nat} (h : 0<y) : 0<I x y := by
  have := CountUp.le_right x y;omega

theorem bF {a : Nat} (b : Nat) {c : Nat} (pa : 0<a) (pc : 0<c) :
    Built (rF a b c) :=
  Built.row a b c _ pc (by simp [Nat.ne_of_gt pa,Shared.kept,Shared.chunk])

theorem bX {a : Nat} (b : Nat) {c : Nat} (pa : 0<a) (pc : 0<c) :
    Built (rX a b c) :=
  Built.row a b c _ pc (by simp [Nat.ne_of_gt pa,Shared.kept,Shared.chunk])

theorem bD (a b : Nat) {c : Nat} (pc : 0<c) :
    Built (rD a b c) :=
  Built.inner a b c _ pc (by simp [Shared.chunk])

theorem exchange {a b c : Nat} (pa : 0<a) (pc : 0<c)
    (g : Built (I a b)) (h : Built (I a c)) : Built (I b c) :=
  Built.det (Built.det (bX b pa pc) g) h

theorem zero : Valid 0 := by
  let u := I (I 0 (E 0 1)) 1
  have pu : 0<u := gtR (Nat.zero_lt_succ _)
  have k : Built (I u 1) :=
    Built.inner 1 0 1 (rK 1 0 1) (Nat.zero_lt_succ _) (by simp [Shared.chunk])
  have id1 := exchange pu (Nat.zero_lt_succ _) k k
  have d : Built (I (I (I (E 0 1) 1) 0) 0) :=
    Built.det (bD 0 1 (c:=1) (by decide)) id1
  exact Valid.atom (a:=0) (b:=0) ⟨Built.zero,fun _ =>
    ⟨_,gtL (gtR (Nat.zero_lt_succ _)),d,d⟩⟩

theorem app (a b : Nat) {c : Nat} (pc : 0<c) : Valid (rF a b c) := by
  refine Valid.arrow (fun h => pos (gtR pc) ?_)
  by_cases pa : 0<a
  · exact Built.det (bF b pa pc) h.1
  obtain ⟨z,pz,f,g⟩ := h.2 (by omega)
  have e : a=0 := by omega
  subst a
  have left : Built (I (I z c) (I 0 c)) := Built.det (bF 0 pz pc) f
  have right : Built (I (I z c) (I b c)) := Built.det (bF b pz pc) g
  exact exchange (gtR pc) (gtR pc) left right

theorem cross {a b c : Nat} (x : Built (rX a b c)) : Valid (rX a b c) := by
  refine Valid.arrow (fun g => Valid.arrow (fun f => Valid.atom ⟨Built.det (Built.det x g.1) f.1,?_⟩))
  intro e
  subst b
  by_cases pa : 0<a
  · exact ⟨a,pa,g.1,f.1⟩
  · exact f.2 (by omega)

theorem diag (a b : Nat) {c : Nat} (pc : 0<c) : Valid (rD a b c) := by
  refine Valid.arrow (fun h => pos ?_ (Built.det (bD a b pc) h.1))
  exact gtL (gtL (Nat.succ_pos _))

theorem complete {n : Nat} (p : Generated n) : Valid n := by
  induction p with
  | zero => exact zero
  | det _ _ f g => exact f.det g
  | row a b c x pc e =>
    have inner (z) (f : z ∈ Shared.chunk a b c) : Valid z := by
      simp only [Shared.chunk,List.mem_cons,List.not_mem_nil,or_false] at f
      rcases f with rfl|rfl|rfl|rfl|rfl|rfl
      · exact app _ _ pc
      · exact pos (gtL (gtL (Nat.succ_pos _))) (Built.inner a b c (rL a b c) pc (by simp [Shared.chunk]))
      · exact diag _ _ pc
      · exact pos (gtL (gtR (Nat.succ_pos _))) (Built.inner a b c (rK a b c) pc (by simp [Shared.chunk]))
      · exact cross (Built.inner a b c _ pc (by simp [Shared.chunk]))
      · exact pos (gtR pc) (Built.inner a b c (rG a b c) pc (by simp [Shared.chunk]))
    have e := (Shared.kept_iff _ _ _ _).mpr e
    unfold Shared.kept at e
    split at e
    · exact inner _ e
    · rename_i pa
      rcases List.mem_cons.mp e with h|h
      · subst x
        exact pos (gtR (gtL pc)) (Built.row a b c (Gate42.rS a b c) pc (by simp [pa,Shared.kept]))
      · exact inner _ h

theorem builds (p : Generated 2) : Built 2 :=
  (asAtom (a:=0) (b:=1) (complete p)).1
end RankField.Transfer

namespace RankPort
theorem correct : arrives first ↔ Gate42.Generated 2 :=
  ⟨reaches.1,fun p => reaches.2 (RankField.Transfer.builds p)⟩
#print axioms correct
end RankPort

