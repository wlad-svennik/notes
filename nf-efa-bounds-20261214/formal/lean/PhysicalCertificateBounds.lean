import PortCertificateBounds
import Correspondence
import InstructionBounds

/-!
From a literal blank-tape halting history to the exact command calculus, with
an explicit bound on the number of commands and on proof-tree nodes.
This module is replayed against each release's actual table and startup proof.
-/
namespace PhysicalCertificateBounds
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
open CommandCertificateBounds
open Unary

/-- One ordinary instruction supplies the borrowed unit used by the launch. -/
theorem spend_once :
    Wall.walk Wall.program 1 (Micro.proj Port133.first) =
      (7, Wall.upd Micro.before.2 6 false) := by
  have general (r : Port133.Reg) :
      Wall.next Wall.program (6, Micro.toRegs (Micro.mem (Micro.borrow r))) =
        (7, Micro.toRegs (Micro.spent r)) := by
    rw [Micro.next_eq _ (by decide)]
    rfl
  change Wall.next Wall.program (6, Micro.toRegs (Micro.mem Port133.first)) = _
  rw [Micro.before, Micro.post]
  exact general Port133.after

/-- A supplied literal halting time bounds its extracted packed-command trace. -/
theorem physical_to_graph (t : Nat)
    (halt : (Boot.run t Wall.blank).q = Wall.terminal) :
    ∃ n, n ≤ t+1 ∧
      (Wall.walk Wall.program n (Micro.proj Port133.first)).1 = Wall.program.halt := by
  obtain ⟨a, pad, route, active⟩ := Wall.reachFull Micro.short_prefix rfl
    Micro.stack_live Micro.cursor_clear
  obtain ⟨j, x, arrived⟩ := route (-10)
  obtain ⟨startup, started⟩ :
      ∃ n, Boot.run n Wall.blank = lift Wall.start (-10) := ⟨_, Wall.seed⟩
  have at_boundary : Boot.run (startup+j) Wall.blank = lift a x := by
    rw [Boot.add, started, arrived]
  have live := Wall.active_live (s := (7, Wall.upd Micro.before.2 6 false)) active (by decide)
  have prefix_le : startup+j ≤ t := by
    by_cases no : startup+j ≤ t
    · exact no
    have ht : t ≤ startup+j := by omega
    have same := Unary.absorbed halt (startup+j-t)
    have bad : (Boot.run (startup+j) Wall.blank).q = Wall.terminal := by
      rw [← Nat.add_sub_of_le ht, Boot.add, same]
      exact halt
    rw [at_boundary] at bad
    exact (live bad).elim
  have residual : (Boot.run (t-(startup+j)) (lift a x)).q = Wall.terminal := by
    rw [← at_boundary, ← Boot.add, Nat.add_sub_of_le prefix_le]
    exact halt
  obtain ⟨n, hn, graph_hit⟩ := Wall.hit_within (s := (7, Wall.upd Micro.before.2 6 false)) Wall.ready active x residual
  have graph_from_start :
      (Wall.walk Wall.program (1+n) (Micro.proj Port133.first)).1 =
        Wall.program.halt := by
    rw [Micro.walk_add, spend_once]
    exact graph_hit
  exact ⟨1+n, by omega, graph_from_start⟩

/-- A supplied literal halting time bounds its packed-command trace. -/
theorem physical_to_port (t : Nat)
    (halt : (Boot.run t Wall.blank).q = Wall.terminal) :
    ∃ k, k ≤ t+1 ∧ (Port133.walk Port133.first k).1 = true := by
  obtain ⟨n, hn, graph_hit⟩ := physical_to_graph t halt
  obtain ⟨k, hk, hit⟩ := Micro.reflect_bound Port133.first n graph_hit
  exact ⟨k, Nat.le_trans hk hn, hit⟩

/-- Every completed nonhalting command prefix lies before a supplied graph halt,
and every register at that prefix has the linear instruction bound. -/
theorem prefix_register_bound (s : Port133.State) (n k B : Nat)
    (initial_bound : ∀ r, (Micro.proj s).2 r ≤ B)
    (halt : (Wall.walk Wall.program n (Micro.proj s)).1 = Wall.program.halt)
    (survives : (Port133.walk s k).1 = false) :
    ∀ r, (Micro.proj (Port133.walk s k).2).2 r ≤ B+n := by
  obtain ⟨j, _, reached, earlier⟩ := Micro.prefix_live s k survives
  have before_halt : j ≤ n := by
    by_cases le : j ≤ n
    · exact le
    exact (earlier n (by omega) halt).elim
  intro r
  have hb := Wall.register_bound Wall.program j initial_bound r
  rw [reached] at hb
  omega

/-- Every observed live command state is linearly bounded in literal time
plus the fixed launch-register allowance. -/
theorem physical_prefix_register_bound (t k B : Nat)
    (initial_bound : ∀ r, (Micro.proj Port133.first).2 r ≤ B)
    (halt : (Boot.run t Wall.blank).q = Wall.terminal)
    (survives : (Port133.walk Port133.first k).1 = false) :
    ∀ r, (Micro.proj (Port133.walk Port133.first k).2).2 r ≤ B+t+1 := by
  obtain ⟨n, hn, graph_hit⟩ := physical_to_graph t halt
  intro r
  have hb := prefix_register_bound Port133.first n k B initial_bound graph_hit survives r
  omega

/-- A literal t-step halt has a finite derivation with at most 2^(t+2)-1 nodes. -/
theorem physical_certificate (t : Nat)
    (halt : (Boot.run t Wall.blank).q = Wall.terminal) :
    ∃ d : Derivation 2, d.nodes ≤ 2 ^ (t+2) - 1 := by
  obtain ⟨k, hk, hit⟩ := physical_to_port t halt
  obtain ⟨d, hd⟩ := PortCertificateBounds.first_certificate k hit
  exact ⟨d, Nat.le_trans hd (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (by omega)) 1)⟩

#print axioms spend_once
#print axioms physical_to_graph
#print axioms prefix_register_bound
#print axioms physical_prefix_register_bound
#print axioms physical_to_port
#print axioms physical_certificate
end PhysicalCertificateBounds
