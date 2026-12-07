import LiteralTableFiles
import CompleteSimulation

namespace NFCS.Binary
def triple171 : Table := binaryTable% (include_str "../machines/NF_CS_171_three_marks.tm")

namespace Triple
set_option maxRecDepth 10000

private def perm (q : Nat) := if q=0 then 53 else if q=48 then 0 else if 53≤q then q+1 else q
private theorem sizes : triple171.states=171 ∧ blank172.states=172 := by decide +kernel
private theorem live {q : Nat} (h : q<171) : perm q<172 := by unfold perm;split <;> (try split) <;> (try split) <;> omega

private def Safe (q r : Nat) : Prop :=
  (q=49 → r/2%2=1) ∧ (q=48 → r/2%2=1 ∨ r/4%2=1) ∧ (q=1 → r%2=1 ∨ r/2%2=1)

private theorem rows (q : Fin 171) (b : Fin 2) (off : ¬(q.val=1 ∧ b.val=0)) :
    let i := triple171.fetch q b
    let j := blank172.fetch (perm q) b
    j.write=i.write ∧ j.move=i.move ∧ j.next=perm i.next ∧ i.next<171 ∧
      (i.next=49 → i.write=true ∧ i.move=.left) ∧
      (i.next=48 → (q.val=49 ∨ i.write=true) ∧ i.move=.left) ∧
      (i.next=1 → q.val=48 ∧ i.move=.right) := by decide +revert +kernel

private inductive Aligned : Config → Config → Prop where
  | working (q l r : Nat) : q<171 → Safe q r → Aligned ⟨q,l,r⟩ ⟨perm q,l,r⟩
  | finished {a b : Config} : Halts triple171 a → Halts blank172 b → Aligned a b

private theorem safe_left {q l r z : Nat} {w : Bool} (hs : Safe q r)
    (a : z=49 → w=true) (b : z=48 → q=49 ∨ w=true) (c : z≠1) :
    Safe z (l%2+2*(w.toNat+2*(r/2))) := by
  obtain ⟨old, _, _⟩ := hs
  refine ⟨fun h => ?_, fun h => ?_, fun h => (c h).elim⟩
  · rw [a h]
    simp
    omega
  · rcases b h with hq|hw
    · right;have := old hq;cases w <;> simp <;> omega
    · left;rw [hw];simp;omega

private theorem safe_right {q r z : Nat} (hs : Safe q r)
    (a : z≠49) (b : z≠48) (c : z=1 → q=48) : Safe z (r/2) := by
  refine ⟨fun h => (a h).elim,fun h => (b h).elim,fun h => ?_⟩
  have hp := hs.2.1 (c h)
  omega

private theorem advances {a b : Config} (h : Aligned a b) :
    Aligned (step triple171 a) (step blank172 b) := by
  cases h with
  | finished ha hb =>
    exact .finished (Controller.halts_after ⟨1,rfl⟩ ha) (Controller.halts_after ⟨1,rfl⟩ hb)
  | working q l r bound safe =>
    by_cases fork : q=1 ∧ r%2=0
    · obtain ⟨rfl,bit⟩ := fork
      have neighbor : r/2%2=1 := by have h := safe.2.2 rfl;omega
      have small : triple171.fetch 1 0=⟨false,.left,171⟩ := by decide +kernel
      have big : blank172.fetch 1 0=⟨true,.right,48⟩ := by decide +kernel
      have last : blank172.fetch 48 1=⟨true,.left,172⟩ := by decide +kernel
      refine .finished ⟨0,?_⟩ ⟨1,?_⟩
      · simp [run,step,sizes.1,bit,small]
      · simp [run,step,sizes.2,perm,bit,big,last,neighbor]
    · have h := rows ⟨q,bound⟩ ⟨r%2,Nat.mod_lt _ (by decide)⟩ fork
      dsimp only at h
      obtain ⟨w,d,z,bound',ha,hb,hc⟩ := h
      simp only [step,sizes.1,sizes.2,bound,live bound,ite_true,w,d,z]
      cases dir : (triple171.fetch q (r%2)).move with
      | left =>
        apply Aligned.working _ _ _ bound'
        exact safe_left safe (fun h => (ha h).1) (fun h => (hb h).1)
          (fun h => by have f := (hc h).2;rw [dir] at f;contradiction)
      | right =>
        apply Aligned.working _ _ _ bound'
        exact safe_right safe (fun h => by have f := (ha h).2;rw [dir] at f;contradiction)
          (fun h => by have f := (hb h).2;rw [dir] at f;contradiction) (fun h => (hc h).1)

private theorem after_run {a b} (h : Aligned a b) (n : Nat) :
    Aligned (run triple171 n a) (run blank172 n b) := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih => exact ih (advances h)

private theorem transfer {a b} (h : Aligned a b) : Halts triple171 a ↔ Halts blank172 b := by
  constructor
  · rintro ⟨n,hn⟩
    have last : ∀ {x y}, Aligned x y → x.q=171 → Halts blank172 y := by
      intro x y eq ended
      cases eq with
      | finished _ hy => exact hy
      | working q l r bound _ => change q=171 at ended;omega
    exact Controller.halts_before ⟨n,rfl⟩ (last (after_run h n) (hn.trans sizes.1))
  · rintro ⟨n,hn⟩
    have last : ∀ {x y}, Aligned x y → y.q=172 → Halts triple171 x := by
      intro x y eq ended
      cases eq with
      | finished hx _ => exact hx
      | working q l r bound _ => change perm q=172 at ended;have := live bound;omega
    exact Controller.halts_before ⟨n,rfl⟩ (last (after_run h n) (hn.trans sizes.2))

theorem three_marks_iff_blank : Halts triple171 ⟨0,7,0⟩ ↔ Halts blank172 ⟨0,0,0⟩ := by
  have boot : Reaches blank172 ⟨0,0,0⟩ ⟨53,7,0⟩ := ⟨3,by decide +kernel⟩
  have sync : Aligned ⟨0,7,0⟩ ⟨53,7,0⟩ := .working 0 7 0 (by decide) (by simp [Safe])
  exact (transfer sync).trans ⟨Controller.halts_before boot, Controller.halts_after boot⟩
#print axioms three_marks_iff_blank
end Triple
end NFCS.Binary
