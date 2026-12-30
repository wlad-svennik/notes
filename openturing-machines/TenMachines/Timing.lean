module
public import TenMachines.Shortcut

/-! An exact relation between finite runs. An accelerated run is a
subsequence of the original one, including the final tape if it halts. -/
@[expose] public section
namespace TenMachines
open OpenTuring.Machine.Packed OpenTuring.PartialRun
variable {slow fast : TM}

theorem times (h : Certificate slow fast) {n : Nat} {x y : Configuration}
    (v : valid x) (run : advance (step fast) x n = some y) :
    ∃ k ≤ n, advance (step slow) x (n+2*k) = some y := by
  induction n generalizing x with
  | zero => exact ⟨0, Nat.le_refl _, run⟩
  | succ n ih =>
    rw [advance_succ_left] at run
    cases f : step fast x with
    | none => simp [f] at run
    | some z =>
      rw [f, Option.bind_some] at run
      have next : valid z := by
        obtain ⟨_,_,_,_,_,ok⟩ := (simulation h).advance (show matchAt x x from ⟨rfl,v⟩) f
        exact ok
      obtain ⟨k,le,finish⟩ := ih next run
      rcases one_or_three h v f with a | b
      · refine ⟨k,by omega,?_⟩
        rw [show n+1+2*k = 1+(n+2*k) by omega]
        exact advance_join a finish
      · refine ⟨k+1,by omega,?_⟩
        rw [show n+1+2*(k+1) = 3+(n+2*k) by omega]
        exact advance_join b finish

private theorem unique_finish {next : Configuration → Option Configuration}
    {x y z : Configuration} {m n : Nat} (a : advance next x m = some y)
    (ay : next y = none) (b : advance next x n = some z) (bz : next z = none) : y = z := by
  have mn := (remaining_of_halted_run a b bz).1
  have nm := (remaining_of_halted_run b a ay).1
  have eq := Nat.le_antisymm mn nm
  subst n
  exact Option.some.inj (a.symm.trans b)

theorem terminal_iff (h : Certificate slow fast) (P : Configuration → Prop) :
    HaltsWith (step fast) blank P ↔ HaltsWith (step slow) blank P := by
  have live : valid blank := by simp [valid, blank]
  have stops : ∀ y, step fast y = none ↔ step slow y = none := by
    intro y
    rw [inactive, inactive, h.size]
  constructor
  · rintro ⟨n,y,r,s,p⟩
    obtain ⟨k,_,r'⟩ := times h live r
    exact ⟨n+2*k,y,r',(stops y).mp s,p⟩
  · rintro ⟨m,y,r,s,p⟩
    obtain ⟨n,z,a,b⟩ := (halting_iff h).mpr ⟨m,y,r,s⟩
    obtain ⟨k,_,a'⟩ := times h live a
    have eq := unique_finish r s a' ((stops z).mp b)
    exact ⟨n,z,a,b,eq ▸ p⟩

end TenMachines
