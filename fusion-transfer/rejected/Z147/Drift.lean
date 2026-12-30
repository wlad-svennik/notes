import Published
namespace Rejected
open Boot
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def blank : Ray := ⟨0,0,0,0⟩
theorem checkpoint :
    run 434 blank = ⟨29,4,2164574872921,0⟩ := by decide +kernel

def trapped (s : Ray) := (s.q = 29 ∨ s.q = 30) ∧ s.right = 0

theorem drift {s : Ray} (h : trapped s) :
    trapped (step s) ∧ (step s).head = s.head + 1 := by
  rcases s with ⟨q,x,l,r⟩
  rcases h with ⟨e,p⟩
  change r = 0 at p
  change q = 29 ∨ q = 30 at e
  subst r
  rcases e with rfl|rfl
  · have action : (Probe.table / (2^(10*(2*29+0%2))))%1024 = 122 := by decide +kernel
    simp only [step,trapped,action]
    simp
  · have action : (Probe.table / (2^(10*(2*30+0%2))))%1024 = 118 := by decide +kernel
    simp only [step,trapped,action]
    simp

theorem forever (t : Nat) :
    trapped (run (434+t) blank) ∧ (run (434+t) blank).head = 4 + (t : Int) := by
  induction t with
  | zero => rw [Nat.add_zero,checkpoint]; exact ⟨⟨Or.inl rfl,rfl⟩,rfl⟩
  | succ t ih =>
    rw [← Nat.add_assoc,add (434+t) 1,run,run]
    obtain ⟨h,e⟩ := drift ih.1
    exact ⟨h, by rw [e,ih.2];omega⟩

theorem never_halts : ¬ Published.Halts Published.machine := by
  rw [Published.literal]
  rintro ⟨t,ht⟩
  change (run t blank).q = 146 at ht
  have fixed (n : Nat) : run n (run t blank) = run t blank := by
    induction n with
    | zero => rfl
    | succ n ih => rw [run,show step (run t blank) = run t blank from ite_eq_left ht,ih]
  have stop := (forever t).1.1
  rw [Nat.add_comm 434 t,add,fixed,ht] at stop
  omega

#print axioms checkpoint
#print axioms forever
#print axioms never_halts
end Rejected
