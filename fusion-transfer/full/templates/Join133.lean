import Port133
namespace Port133

theorem join133 (s : State) (j k : Nat) :
    walk s (j+k) =
    let a := walk s j
    let b := walk a.2 k
    (a.1 || b.1, b.2) := by
  induction j generalizing s with
  | zero => simp [walk]
  | succ j ih => rw [Nat.succ_add,walk,ih,walk];simp only [Bool.or_assoc]

theorem later133 (s : State) (i j : Nat) (p : (walk (walk s i).2 j).1=true) :
    arrives s := by
  refine ⟨i+j,?_⟩
  rw [join133]
  simp only [p,Bool.or_true]

theorem safePrefix {P : Prop} (s : State) (t : Nat)
    (sat : (walk s t).1 = true → P)
    (aligned : arrives (walk s t).2 ↔ P) : arrives s ↔ P := by
  constructor
  · rintro ⟨k,hk⟩
    have hm : (walk s (t+k)).1=true := by
      rw [Nat.add_comm,join133]
      simp only [hk,Bool.true_or]
    simp only [join133,Bool.or_eq_true] at hm
    exact hm.elim sat (fun q => aligned.mp ⟨k,q⟩)
  · intro p
    obtain ⟨k,hk⟩ := aligned.mpr p
    exact later133 s t k hk

/-- Allow the cursor to agree with the epoch index only on initial entry
and at the coverage witnesses. All other complete epochs can have a residue. -/
theorem chain {P : Prop} (s : Nat → State) (d : Nat → Nat) (b : Nat)
    (pos : ∀ i, b ≤ i → 0 < d i)
    (go : ∀ i, b ≤ i → (walk (s i) (d i)).2 = s (i+1))
    (correct : ∀ i, b ≤ i → (walk (s i) (d i)).1 = true → P)
    (cover : P → ∃ i, b ≤ i ∧ (walk (s i) (d i)).1 = true) : arrives (s b) ↔ P := by
  constructor
  · rintro ⟨k,hk⟩
    suffices ∀ i k, b ≤ i → (walk (s i) k).1=true → P from this b k (Nat.le_refl _) hk
    intro i k
    induction k using Nat.strongRecOn generalizing i with
    | ind k ih =>
      intro hi e
      have big : (walk (s i) (d i + (k-d i))).1=true := by
        rw [show d i + (k-d i) = k+(d i-k) by omega,join133]
        simp only [e,Bool.true_or]
      simp only [join133,go i hi,Bool.or_eq_true] at big
      refine big.elim (correct i hi) (fun u => ?_)
      have kpos : 0<k := by
        cases k with
        | zero => contradiction
        | succ _ => omega
      have dp := pos i hi
      exact ih (k-d i) (by omega) (i+1) (by omega) u
  · intro h
    obtain ⟨i,hi,hg⟩ := cover h
    have descend (n : Nat) : arrives (s (b+n)) → arrives (s b) := by
      induction n with
      | zero => exact id
      | succ n ih =>
        rintro ⟨k,e⟩
        apply ih
        apply later133 (s (b+n)) (d (b+n)) k
        rw [go _ (by omega)]
        exact e
    apply descend (i-b)
    rw [Nat.add_sub_of_le hi]
    exact ⟨_,hg⟩
#print axioms chain
#print axioms safePrefix
end Port133
