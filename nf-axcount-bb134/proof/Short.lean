import Seed
namespace Wall
open Unary
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem short_set (v : Regs) (j : Slot) (b : Bool) (_hh : j.val < 7) :
    shortList (upd v j b) = (shortList v).set j.val (after b (v j)) := by
  apply List.ext_getElem
  · simp [shortList, fileList]
  · intro k hk hk'
    simp only [shortList, fileList, List.getElem_set, List.getElem_take, List.getElem_ofFn, upd, Fin.ext_iff]
    by_cases he : k = j.val
    · rw [ite_eq_left he, ite_eq_left he.symm]
    · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]

theorem short_progress (b : Bool) (j : Slot) (v : Regs) (pad : Nat) (r : Bits) (hh : j.val < 7) :
    Prog (lt (selector b j.val) (stored (shortList v) pad) (i r))
      (rt (ret (works b (v j)))
        (stored (shortList (upd v j b)) (pad + (works b (v j)).toNat)) (i r)) := by
  let ps := (shortList v).take j.val
  let vs := (shortList v).drop (j.val + 1)
  have hj : j.val < (shortList v).length := by simpa [shortList,fileList] using hh
  have hp : ps.length = j.val := by
    exact (List.length_take).trans (Nat.min_eq_left (Nat.le_of_lt hj))
  have old : shortList v = ps ++ v j :: vs := by
    have keep : shortList v = (shortList v).set j.val (v j) := by
      apply List.ext_getElem
      · simp
      · intro k hk hk'
        rw [List.getElem_set]
        by_cases h : j.val = k
        · subst k
          simp only [shortList, fileList, List.getElem_take, List.getElem_ofFn, ↓reduceIte]
        · simp [h]
    exact keep.trans (by rw [List.set_eq_take_append_cons_drop, ite_eq_left hj])
  have new : shortList (upd v j b) = ps ++ after b (v j) :: vs := by
    rw [short_set _ _ _ hh, List.set_eq_take_append_cons_drop, ite_eq_left hj]
  have p := engine_progress b ps (by rw [hp]; exact j.isLt) (v j) vs pad r
  rw [hp, ← old, ← new] at p
  exact p

def shortActive (g : Graph) (pc : Nat) (v : Regs) (pad : Nat) (a : Cell) : Prop :=
  if pc=g.halt then stop a else
    pc<g.halt ∧ Holds (g.node pc).zero v ∧ Go a (shortPort (g.node pc) v pad)

theorem shortBackward {g : Graph} {pc : Nat} {v : Regs} {pad : Nat} {a b : Cell}
    (e : Go a b) (h : shortActive g pc v pad b) : shortActive g pc v pad a := by
  unfold shortActive at *
  by_cases eq : pc = g.halt <;> simp only [eq, ↓reduceIte] at h ⊢
  · exact earlier e [] .stop h
  · exact ⟨h.1,h.2.1,e.trans h.2.2⟩

theorem shortChecked {g : Graph} {pc z : Nat} {v : Regs} (hz : Holds z v) (pad : Nat)
   {k : Nat} {a : Cell} (h : check g pc z k a = true) : shortActive g pc v pad (shortDrive a v pad) := by
  induction k generalizing a with
  | zero => simp [check] at h
  | succ n ih =>
    have e := sound fuel a (stored (shortList v) pad)
    cases hs : scan fuel a with
    | bad => simp [check,hs] at h
    | stop =>
       rw [hs] at e
       simp only [check,hs,decide_eq_true_eq] at h
       rw [shortActive,ite_eq_left h]
       exact e
    | issue q w =>
       rw [hs] at e
       change Go (shortDrive a v pad) (lt q (stored (shortList v) pad) w) at e
       simp only [check,hs] at h
       split at h
       next matchq =>
         simp only [Bool.and_eq_true,decide_eq_true_eq] at h
         obtain ⟨⟨hp,hm⟩,hw⟩ := h
         rw [shortActive,ite_eq_right (Nat.ne_of_lt hp)]
         rw [matchq,hw] at e
         exact ⟨hp,weakMask hz hm,e⟩
       next =>
         cases w with
         | nil => contradiction
         | cons b r =>
           cases b with
           | false => contradiction
           | true =>
             simp only [Bool.and_eq_true,decide_eq_true_eq] at h
             obtain ⟨⟨⟨sel,hbit⟩,hslot⟩,hn⟩ := h
             have f := short_progress false (toSlot q) v pad r hslot
             obtain ⟨df,du⟩ := failed hz _ hbit
             rw [df,du] at f
             rw [sel] at e
             have prog := e.thenProg f
             apply shortBackward _ (ih hn)
             intro p
             obtain ⟨m,_,t,u⟩ := prog p
             exact ⟨m,t,u⟩

theorem shortAdvance {g : Graph} (h : Closed g) (s : Nat × Regs) {p : Nat} {a : Cell}
    (hs : shortActive g s.1 s.2 p a) (alive : s.1 ≠ g.halt)
    (hslot : (g.node s.1).j.val < 7) :
    ∃ b pad, p ≤ pad ∧ Prog a b ∧ shortActive g (next g s).1 (next g s).2 pad b := by
  rw [shortActive,ite_eq_right alive] at hs
  obtain ⟨bound,hz,ha⟩ := hs
  let d := g.node s.1
  let v := s.2
  let ok := works d.b (v d.j)
  have both := Bool.and_eq_true _ _ |>.mp (h _ bound)
  have br : branch g d ok = true := by
    cases ok
    · exact both.2
    · exact both.1
  have ho : d.valid ok = true := possible hz
  simp only [branch,ho,Bool.not_true,Bool.false_or] at br
  have e := shortChecked (newMask hz d.b d.j) (p + ok.toNat) br
  exact ⟨_,_,Nat.le_add_right _ _,ha.thenProg (short_progress d.b d.j v p (bits 49 d.digits ++ suffix) hslot),e⟩


theorem frame : shortActive program entry regs 443 start := shortChecked mask0 443 begin0
#print axioms short_progress
#print axioms shortAdvance
#print axioms frame
end Wall
