import CountClauses

set_option autoImplicit false

/-!
# The injection variant of the Cantorian clauses

`HostTerm.lean` has the axioms N for a truth assignment `τ` to the atoms between closed terms,
and `CountClauses.lean` the symbol `usT` (the set of the singletons of the members of a set).
This file adds ten symbols and the clause schemes `KSat τ q`:

* `kgT x y`, used as `kgT x (usT x)`: the graph of the singleton map on `x`;
* the flags `k1T f w`, `k2T f w`, `k3T f w`, used with `w = kwT x = ⟨x, usT x⟩`: the atom
  `f ∈ kjT f (kwT x)` says that `f` satisfies the `j`-th of the three conditions of "`f` maps
  `x` one-to-one onto `usT x`": every member of `x` has an image, every member of `usT x` is
  an image, and two pairs of `f` have the same first component exactly when they have the same
  second component;
* the witnesses `kaT`, `ksT`, `kwaT`, `kwsT`, `kwcT`, `kwtT`: counterexamples to the three
  conditions when the flag is false.

The clauses: the three clauses for `usT`; for each flag, the clauses that make the witnesses
counterexamples when the flag is false; and, when flags 1 and 3 are true,

* `c1`: `a ∈ x` implies `⟨a, {a}⟩ ∈ kgT x (usT x)`;
* `c2`, `c3`: every member `p` of `kgT x (usT x)` is `⟨b, {b}⟩` for `b = p1T p`, a member
  of `x`.
-/

section terms

variable {N : Type} [CommSemiring N]

/-- The graph of the singleton map; used as `kgT x (usT x)`. -/
def kgT (x y : N) : N := tm 22 x y
/-- The flag of the first condition. -/
def k1T (f w : N) : N := tm 23 f w
/-- The flag of the second condition. -/
def k2T (f w : N) : N := tm 24 f w
/-- The flag of the third condition. -/
def k3T (f w : N) : N := tm 25 f w
/-- A member of `x` without an image. -/
def kaT (f w : N) : N := tm 26 f w
/-- A member of `usT x` that is not an image. -/
def ksT (f w : N) : N := tm 27 f w
/-- The four components of a counterexample to the third condition. -/
def kwaT (f w : N) : N := tm 28 f w
def kwsT (f w : N) : N := tm 29 f w
def kwcT (f w : N) : N := tm 30 f w
def kwtT (f w : N) : N := tm 31 f w
/-- The pair `⟨x, usT x⟩`. -/
def kwT (x : N) : N := opT x (usT x)

end terms

/-- The truth assignment `τ` satisfies every instance of the clauses for the Axiom of Cantorian
Sets whose atoms have codes below `q`. -/
structure KSat {N : Type} [CommSemiring N] [PartialOrder N] (τ : N → Prop) (q : N) : Prop where
  u1a : ∀ s x : N, aIn s (usT x) + 1 ≤ q → aEq s (sgT (elT s)) + 1 ≤ q →
    τ (aIn s (usT x)) → τ (aEq s (sgT (elT s)))
  u1b : ∀ s x : N, aIn s (usT x) + 1 ≤ q → aIn (elT s) x + 1 ≤ q →
    τ (aIn s (usT x)) → τ (aIn (elT s) x)
  u2 : ∀ a x : N, aIn a x + 1 ≤ q → aIn (sgT a) (usT x) + 1 ≤ q →
    τ (aIn a x) → τ (aIn (sgT a) (usT x))
  k1a : ∀ f x : N, aIn f (k1T f (kwT x)) + 1 ≤ q → aIn (kaT f (kwT x)) x + 1 ≤ q →
    ¬ τ (aIn f (k1T f (kwT x))) → τ (aIn (kaT f (kwT x)) x)
  k1b : ∀ f x b : N, aIn f (k1T f (kwT x)) + 1 ≤ q → aIn b x + 1 ≤ q → aIn (opT (kaT f (kwT x)) (sgT b)) f + 1 ≤ q →
    ¬ τ (aIn f (k1T f (kwT x))) → τ (aIn b x) → ¬ τ (aIn (opT (kaT f (kwT x)) (sgT b)) f)
  k2a : ∀ f x : N, aIn f (k2T f (kwT x)) + 1 ≤ q → aIn (ksT f (kwT x)) (usT x) + 1 ≤ q →
    ¬ τ (aIn f (k2T f (kwT x))) → τ (aIn (ksT f (kwT x)) (usT x))
  k2b : ∀ f x a : N, aIn f (k2T f (kwT x)) + 1 ≤ q → aIn a x + 1 ≤ q → aIn (opT a (ksT f (kwT x))) f + 1 ≤ q →
    ¬ τ (aIn f (k2T f (kwT x))) → τ (aIn a x) → ¬ τ (aIn (opT a (ksT f (kwT x))) f)
  k3a : ∀ f x : N, aIn f (k3T f (kwT x)) + 1 ≤ q → aIn (kwaT f (kwT x)) x + 1 ≤ q →
    ¬ τ (aIn f (k3T f (kwT x))) → τ (aIn (kwaT f (kwT x)) x)
  k3c : ∀ f x : N, aIn f (k3T f (kwT x)) + 1 ≤ q → aIn (kwcT f (kwT x)) x + 1 ≤ q →
    ¬ τ (aIn f (k3T f (kwT x))) → τ (aIn (kwcT f (kwT x)) x)
  k3s : ∀ f x : N, aIn f (k3T f (kwT x)) + 1 ≤ q → aIn (kwsT f (kwT x)) (usT x) + 1 ≤ q →
    ¬ τ (aIn f (k3T f (kwT x))) → τ (aIn (kwsT f (kwT x)) (usT x))
  k3t : ∀ f x : N, aIn f (k3T f (kwT x)) + 1 ≤ q → aIn (kwtT f (kwT x)) (usT x) + 1 ≤ q →
    ¬ τ (aIn f (k3T f (kwT x))) → τ (aIn (kwtT f (kwT x)) (usT x))
  k3p : ∀ f x : N, aIn f (k3T f (kwT x)) + 1 ≤ q → aIn (opT (kwaT f (kwT x)) (kwsT f (kwT x))) f + 1 ≤ q →
    ¬ τ (aIn f (k3T f (kwT x))) → τ (aIn (opT (kwaT f (kwT x)) (kwsT f (kwT x))) f)
  k3q : ∀ f x : N, aIn f (k3T f (kwT x)) + 1 ≤ q → aIn (opT (kwcT f (kwT x)) (kwtT f (kwT x))) f + 1 ≤ q →
    ¬ τ (aIn f (k3T f (kwT x))) → τ (aIn (opT (kwcT f (kwT x)) (kwtT f (kwT x))) f)
  k3o : ∀ f x : N, aIn f (k3T f (kwT x)) + 1 ≤ q → aEq (kwaT f (kwT x)) (kwcT f (kwT x)) + 1 ≤ q → aEq (kwsT f (kwT x)) (kwtT f (kwT x)) + 1 ≤ q →
    ¬ τ (aIn f (k3T f (kwT x))) → ¬ τ (aEq (kwaT f (kwT x)) (kwcT f (kwT x))) → τ (aEq (kwsT f (kwT x)) (kwtT f (kwT x)))
  k3n : ∀ f x : N, aIn f (k3T f (kwT x)) + 1 ≤ q → aEq (kwaT f (kwT x)) (kwcT f (kwT x)) + 1 ≤ q → aEq (kwsT f (kwT x)) (kwtT f (kwT x)) + 1 ≤ q →
    ¬ τ (aIn f (k3T f (kwT x))) → τ (aEq (kwaT f (kwT x)) (kwcT f (kwT x))) → ¬ τ (aEq (kwsT f (kwT x)) (kwtT f (kwT x)))
  c1 : ∀ f x a : N, aIn f (k1T f (kwT x)) + 1 ≤ q → aIn f (k2T f (kwT x)) + 1 ≤ q → aIn f (k3T f (kwT x)) + 1 ≤ q → aIn a x + 1 ≤ q → aIn (opT a (sgT a)) (kgT x (usT x)) + 1 ≤ q →
    τ (aIn f (k1T f (kwT x))) → τ (aIn f (k3T f (kwT x))) → τ (aIn a x) → τ (aIn (opT a (sgT a)) (kgT x (usT x)))
  c2 : ∀ f x p : N, aIn f (k1T f (kwT x)) + 1 ≤ q → aIn f (k2T f (kwT x)) + 1 ≤ q → aIn f (k3T f (kwT x)) + 1 ≤ q → aIn p (kgT x (usT x)) + 1 ≤ q → aIn (p1T p) x + 1 ≤ q →
    τ (aIn f (k1T f (kwT x))) → τ (aIn f (k3T f (kwT x))) → τ (aIn p (kgT x (usT x))) → τ (aIn (p1T p) x)
  c3 : ∀ f x p : N, aIn f (k1T f (kwT x)) + 1 ≤ q → aIn f (k2T f (kwT x)) + 1 ≤ q → aIn f (k3T f (kwT x)) + 1 ≤ q → aIn p (kgT x (usT x)) + 1 ≤ q → aIn (p1T p) x + 1 ≤ q → aEq p (opT (p1T p) (sgT (p1T p))) + 1 ≤ q →
    τ (aIn f (k1T f (kwT x))) → τ (aIn f (k3T f (kwT x))) → τ (aIn p (kgT x (usT x))) → τ (aEq p (opT (p1T p) (sgT (p1T p))))

namespace KSat

variable {N : Type} [CommSemiring N] [PartialOrder N] {τ τ' : N → Prop} {q q' : N}

/-- Two truth assignments that agree below `q` satisfy the same instances below `q`. -/
theorem congr (hag : ∀ i : N, i + 1 ≤ q → (τ i ↔ τ' i)) (h : KSat τ q) : KSat τ' q where
  u1a := fun s x h1 h2 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    exact h.u1a s x h1 h2
  u1b := fun s x h1 h2 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    exact h.u1b s x h1 h2
  u2 := fun a x h1 h2 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    exact h.u2 a x h1 h2
  k1a := fun f x h1 h2 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    exact h.k1a f x h1 h2
  k1b := fun f x b h1 h2 h3 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    try rw [← hag _ h3]
    exact h.k1b f x b h1 h2 h3
  k2a := fun f x h1 h2 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    exact h.k2a f x h1 h2
  k2b := fun f x a h1 h2 h3 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    try rw [← hag _ h3]
    exact h.k2b f x a h1 h2 h3
  k3a := fun f x h1 h2 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    exact h.k3a f x h1 h2
  k3c := fun f x h1 h2 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    exact h.k3c f x h1 h2
  k3s := fun f x h1 h2 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    exact h.k3s f x h1 h2
  k3t := fun f x h1 h2 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    exact h.k3t f x h1 h2
  k3p := fun f x h1 h2 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    exact h.k3p f x h1 h2
  k3q := fun f x h1 h2 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    exact h.k3q f x h1 h2
  k3o := fun f x h1 h2 h3 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    try rw [← hag _ h3]
    exact h.k3o f x h1 h2 h3
  k3n := fun f x h1 h2 h3 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    try rw [← hag _ h3]
    exact h.k3n f x h1 h2 h3
  c1 := fun f x a h1 h2 h3 h4 h5 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    try rw [← hag _ h3]
    try rw [← hag _ h4]
    try rw [← hag _ h5]
    exact h.c1 f x a h1 h2 h3 h4 h5
  c2 := fun f x p h1 h2 h3 h4 h5 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    try rw [← hag _ h3]
    try rw [← hag _ h4]
    try rw [← hag _ h5]
    exact h.c2 f x p h1 h2 h3 h4 h5
  c3 := fun f x p h1 h2 h3 h4 h5 h6 => by
    try rw [← hag _ h1]
    try rw [← hag _ h2]
    try rw [← hag _ h3]
    try rw [← hag _ h4]
    try rw [← hag _ h5]
    try rw [← hag _ h6]
    exact h.c3 f x p h1 h2 h3 h4 h5 h6

/-- Satisfaction below `q` implies satisfaction below every smaller bound. -/
theorem mono (hq : q' ≤ q) (h : KSat τ q) : KSat τ q' where
  u1a := fun s x h1 h2 => h.u1a s x (le_trans h1 hq) (le_trans h2 hq)
  u1b := fun s x h1 h2 => h.u1b s x (le_trans h1 hq) (le_trans h2 hq)
  u2 := fun a x h1 h2 => h.u2 a x (le_trans h1 hq) (le_trans h2 hq)
  k1a := fun f x h1 h2 => h.k1a f x (le_trans h1 hq) (le_trans h2 hq)
  k1b := fun f x b h1 h2 h3 => h.k1b f x b (le_trans h1 hq) (le_trans h2 hq) (le_trans h3 hq)
  k2a := fun f x h1 h2 => h.k2a f x (le_trans h1 hq) (le_trans h2 hq)
  k2b := fun f x a h1 h2 h3 => h.k2b f x a (le_trans h1 hq) (le_trans h2 hq) (le_trans h3 hq)
  k3a := fun f x h1 h2 => h.k3a f x (le_trans h1 hq) (le_trans h2 hq)
  k3c := fun f x h1 h2 => h.k3c f x (le_trans h1 hq) (le_trans h2 hq)
  k3s := fun f x h1 h2 => h.k3s f x (le_trans h1 hq) (le_trans h2 hq)
  k3t := fun f x h1 h2 => h.k3t f x (le_trans h1 hq) (le_trans h2 hq)
  k3p := fun f x h1 h2 => h.k3p f x (le_trans h1 hq) (le_trans h2 hq)
  k3q := fun f x h1 h2 => h.k3q f x (le_trans h1 hq) (le_trans h2 hq)
  k3o := fun f x h1 h2 h3 => h.k3o f x (le_trans h1 hq) (le_trans h2 hq) (le_trans h3 hq)
  k3n := fun f x h1 h2 h3 => h.k3n f x (le_trans h1 hq) (le_trans h2 hq) (le_trans h3 hq)
  c1 := fun f x a h1 h2 h3 h4 h5 => h.c1 f x a (le_trans h1 hq) (le_trans h2 hq) (le_trans h3 hq) (le_trans h4 hq) (le_trans h5 hq)
  c2 := fun f x p h1 h2 h3 h4 h5 => h.c2 f x p (le_trans h1 hq) (le_trans h2 hq) (le_trans h3 hq) (le_trans h4 hq) (le_trans h5 hq)
  c3 := fun f x p h1 h2 h3 h4 h5 h6 => h.c3 f x p (le_trans h1 hq) (le_trans h2 hq) (le_trans h3 hq) (le_trans h4 hq) (le_trans h5 hq) (le_trans h6 hq)

end KSat
