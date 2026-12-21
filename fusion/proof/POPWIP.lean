/- R. Gutin. A sequent presentation of the Fusion proof search.
   The same file checks against all three generated numerical programs. -/
import Verify

namespace FusionSequents
open CountUp (I E pair unpair unpair_pair)
open Gate42 (Generated kept)

abbrev Atom := Nat × Nat
def atom (p : Atom) := I p.1 p.2

def encode : List Atom → Atom → Nat
  | [], r => atom r
  | p :: rest, r => E (atom p) (encode rest r)

inductive Proves : List Atom → Atom → Prop
  | start : Proves [] (0,0)
  | row (a b c : Nat) (hc : 0 < c) (Γ : List Atom) (r : Atom)
      (h : encode Γ r ∈ kept a b c) : Proves Γ r
  | popwip {p Γ r} : Proves [] p → Proves (p :: Γ) r → Proves Γ r

theorem sound {Γ r} (pr : Proves Γ r) : Generated (encode Γ r) := by
  induction pr with
  | start => exact Generated.zero
  | row a b c hc Γ r h => exact Generated.row a b c _ hc h
  | popwip _ _ hp hr => exact Generated.det hr hp

theorem permitted {a b c n} (h : n ∈ kept a b c) :
    ∃ Γ r, encode Γ r = n := by
  unfold kept at h
  split at h <;> simp only [Gate42.chunk, List.mem_cons, List.not_mem_nil, or_false,
    Gate42.rRow1, Gate42.rRow2, Gate42.rRow3, Gate42.rRow4, Gate42.rRow5,
    Gate42.rRow6, Gate42.rLast, Gate42.rP] at h
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact ⟨[],(_, _),rfl⟩
      | exact ⟨[(_, _)],(_, _),rfl⟩
      | exact ⟨[(_, _),(_, _)],(_, _),rfl⟩
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact ⟨[],(_, _),rfl⟩
      | exact ⟨[(_, _)],(_, _),rfl⟩
      | exact ⟨[(_, _),(_, _)],(_, _),rfl⟩

private theorem splitE {x y a b : Nat} (h : E x y = E a b) : x = a ∧ y = b := by
  unfold E I at h
  have e := congrArg unpair (show pair y x = pair b a by omega)
  rw [unpair_pair, unpair_pair] at e
  exact ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩

private theorem splitAtom {p q : Atom} (h : atom p = atom q) : p = q := by
  have e := splitE (x:=p.1) (y:=p.2) (a:=q.1) (b:=q.2) (congrArg Nat.succ h)
  exact Prod.ext e.1 e.2

private theorem evenOdd (p : Atom) (u v : Nat) : atom p ≠ E u v := by
  unfold atom E I
  omega

private theorem readFact {Γ r p} (pr : Proves Γ r) (h : encode Γ r = atom p) :
    Proves [] p := by
  cases Γ with
  | nil =>
    have e : r = p := splitAtom h
    exact e ▸ pr
  | cons q qs => exact False.elim (evenOdd p _ _ h.symm)

theorem complete {n} (h : Generated n) : ∃ Γ r, Proves Γ r ∧ encode Γ r = n := by
  induction h with
  | zero => exact ⟨[],(0,0),.start,rfl⟩
  | row a b c n hc hn =>
    obtain ⟨Γ,r,rfl⟩ := permitted hn
    exact ⟨Γ,r,.row a b c hc Γ r hn,rfl⟩
  | @det u v _ _ left right =>
    obtain ⟨Γ,r,pr,eq⟩ := left
    obtain ⟨Δ,s,ps,es⟩ := right
    cases Γ with
    | nil => exact False.elim (evenOdd r u v eq)
    | cons p rest =>
      rw [encode] at eq
      obtain ⟨h1,h2⟩ := splitE eq
      exact ⟨rest,r,.popwip (readFact ps (es.trans h1.symm)) pr,h2⟩

theorem fact (p : Atom) : Generated (atom p) ↔ Proves [] p := by
  constructor
  · intro h
    obtain ⟨Γ,r,pr,eq⟩ := complete h
    exact readFact pr eq
  · intro h
    exact sound h

open NFCS.Binary
theorem blank_popwip : Halts compact ⟨0,0,0⟩ ↔ Proves [] (0,1) :=
  FusionSearch.table_checked.2.2.2.2.trans (fact (0,1))

#print axioms blank_popwip
end FusionSequents
