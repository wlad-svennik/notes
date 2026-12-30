module
public import TenMachines.BinaryTM
public import TenMachines.Shortcut

/-! Adapter for the absorbing semantics in NFCS.Binary. The terminal step
still writes and moves. The packed machine has no action *after* that step. -/

@[expose] public section
namespace TenMachines.Bridge
open OpenTuring.Machine.Packed OpenTuring.PartialRun
open OpenTuring.Machine.Simulation
open NFCS.Binary (Config Table Instr)

def embed (x : Config) : Configuration := ⟨x.q,x.left,x.right⟩

def code (i : Instr) : Nat :=
  4*i.next + 2*i.write.toNat + (match i.move with | .left => 0 | .right => 1)

structure Agrees (t : Table) (m : TM) : Prop where
  size : t.states = m.workingStates
  rows : ∀ i : Fin t.states, ∀ b : Fin 2,
    m.table.lookup (2*i.val + b.val) = code (t.fetch i.val b.val) ∧
      (t.fetch i.val b.val).next ≤ t.states

variable {t : Table} {m : TM}

theorem sameStep (a : Agrees t m) (x : Config) (live : x.q < t.states) :
    step m (embed x) = some (embed (NFCS.Binary.step t x)) ∧
    (NFCS.Binary.step t x).q ≤ t.states := by
  have edge := a.rows ⟨x.q,live⟩ ⟨x.right%2,by omega⟩
  dsimp only at edge
  have bound : ¬ m.workingStates ≤ x.q := by rw [← a.size]; omega
  simp only [step, embed, NFCS.Binary.step, live, bound, ↓reduceIte, edge.1]
  generalize e : t.fetch x.q (x.right % 2) = i
  have le := edge.2
  rw [e] at le
  rcases i with ⟨write,dir,next⟩
  have d0 : ¬ 4 * next % 2 = 1 := by omega
  have d1 : (4 * next + 1) % 2 = 1 := by omega
  have d3 : (4 * next + 2 + 1) % 2 = 1 := by omega
  cases dir <;> cases write <;> simp [code, d0, d1, d3] at le ⊢
  all_goals omega

theorem sameRun (a : Agrees t m) (x : Config) (ok : x.q ≤ t.states) (k : Nat)
    (y : Configuration) (r : advance (step m) (embed x) k = some y) :
    embed (NFCS.Binary.run t k x) = y ∧ y.state ≤ t.states := by
  induction k generalizing x with
  | zero =>
    have := Option.some.inj r
    subst y
    exact ⟨rfl,ok⟩
  | succ k ih =>
    rw [advance_succ_left] at r
    by_cases active : x.q < t.states
    · obtain ⟨edge,good⟩ := sameStep a x active
      rw [edge,Option.bind_some] at r
      exact ih _ good r
    · have stop : step m (embed x) = none := (inactive _ _).mpr (by
        rw [← a.size]; simp only [embed]; omega)
      rw [stop] at r
      contradiction

theorem equivalent (a : Agrees t m) (x : Config) (ok : x.q ≤ t.states) :
    NFCS.Binary.Halts t x ↔ Halts (step m) (embed x) := by
  constructor
  · rintro ⟨k,hk⟩
    induction k generalizing x with
    | zero =>
      change x.q = t.states at hk
      exact ⟨0,_,rfl,(inactive _ _).mpr (by simp [embed,hk,a.size])⟩
    | succ k ih =>
      by_cases active : x.q < t.states
      · obtain ⟨edge,good⟩ := sameStep a x active
        obtain ⟨n,y,ran,stop⟩ := ih _ good hk
        exact ⟨n+1,y,by rw [advance_succ_left, edge]; exact ran,stop⟩
      · exact ⟨0,_,rfl,(inactive _ _).mpr (by rw [← a.size]; simp only [embed]; omega)⟩
  · rintro ⟨k,y,ran,stop⟩
    obtain ⟨eq,bound⟩ := sameRun a x ok k y ran
    have le := (inactive _ _).mp stop
    rw [← a.size] at le
    refine ⟨k, ?_⟩
    change (embed (NFCS.Binary.run t k x)).state = _
    rw [eq]
    exact Nat.le_antisymm bound le

theorem blank_equivalence (a : Agrees t m) :
    NFCS.Binary.Halts t ⟨0,0,0⟩ ↔ Stops m :=
  equivalent a _ (Nat.zero_le _)

end TenMachines.Bridge
