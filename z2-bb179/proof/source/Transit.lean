import Install
import Closed

namespace Wall
open Unary
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem forget {a b : Cell} (h : Prog a b) : Go a b := by
  intro x
  obtain ⟨k,_,y,e⟩ := h x
  exact ⟨k,y,e⟩

theorem shortWalk (s : State) (n : Nat) {a : Cell} {p : Nat}
    (ha : shortActive program s.1 s.2 p a)
    (path : ∀ i < n, (walk program i s).1 ≠ program.halt ∧
                       (program.node (walk program i s).1).j.val < 7) :
    ∃ b q, p ≤ q ∧ Go a b ∧
      shortActive program (walk program n s).1 (walk program n s).2 q b := by
  induction n generalizing a p s with
  | zero => exact ⟨a,p,Nat.le_refl _,idgo _,ha⟩
  | succ n ih =>
    obtain ⟨ne,j⟩ := path 0 (Nat.zero_lt_succ n)
    obtain ⟨b,q,le,go,hb⟩ := shortAdvance ready s ha ne j
    obtain ⟨c,r,le',go',hc⟩ := ih (next program s) hb
      (fun i hi => path (i+1) (Nat.succ_lt_succ hi))
    exact ⟨c,r,Nat.le_trans le le',(forget go).trans go',hc⟩

theorem emptySite : (program.node 6).sel = 24 ∧ (program.node 6).zero = 4 ∧
    (program.node 6).yes = 7 ∧ (program.node 6).j = 7 ∧ (program.node 6).b = false := by
  decide +kernel

theorem afterInstall : check program 7 4 6 ((program.node 6).jump true) = true := by
  decide +kernel

theorem promote {v : Regs} {a : Cell} {p : Nat}
    (ha : shortActive program 6 v (p+1) a) (hs : 0 < v 6) (hw : v 7 = 0) :
    ∃ b, Prog a b ∧ active program 7 (upd v 6 false) (p+1) b := by
  rw [shortActive,ite_eq_right (show 6 ≠ program.halt by decide +kernel)] at ha
  obtain ⟨_,hz,h⟩ := ha
  rw [emptySite.2.1] at hz
  have hnew : Holds 4 (upd v 6 false) := by
    have m := newMask hz false 6
    rw [show works false (v 6) = true by simp [works,Nat.ne_of_gt hs]] at m
    exact m
  have act := checked hnew (p+1) afterInstall
  unfold shortPort at h
  rw [emptySite.1] at h
  exact ⟨_,h.thenProg (install v hs hw p (bits 49 (program.node 6).digits ++ suffix)),act⟩

theorem reachFull {s : State} (path : ShortPath first s) (pc : s.1 = 6)
    (hs : 0 < s.2 6) (hw : s.2 7 = 0) :
    ∃ b p, Go start b ∧ active program 7 (upd s.2 6 false) p b := by
  obtain ⟨n,e,k⟩ := path
  obtain ⟨a,q,le,h,v⟩ := shortWalk first n frame k
  rw [e,pc] at v
  cases q with
  | zero => omega
  | succ p =>
    obtain ⟨b,m,hb⟩ := promote v hs hw
    exact ⟨b,p+1,h.trans (forget m),hb⟩

#print axioms shortWalk
#print axioms promote
#print axioms reachFull
end Wall
