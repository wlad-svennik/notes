import RankEpoch

namespace RankPort
open Port133 (State)
open CountUp (E pair stack)
open Ranked133 (M seed regs pack feed gen live)
open RankField (Script tick Hit hit_cons man ax exec idle gain Ends read tail_pair read_pair)
set_option maxHeartbeats 350000
set_option maxRecDepth 16000

/-- At this startup point the machine enters the AX header with
top 8, cache 0, stack [4], argument 1, rank 3, and empty cursor.
The equivalent one-field state below decodes directly into that AX. -/
def startM : M := ⟨8,[],0,4⟩
def opening : State := ⟨regs 3 startM,pair 2 0⟩
def first : State := ⟨pack (tick ⟨8,[4],0,4⟩ 2),0⟩

theorem opened : advance opening = (false,first) := by
  have e := issue_pack (Ranked133.carry 3 startM) (pair 2 0)
  have ne := live 3 (tick startM 2)
  have t := transported 3 startM 2
  simp only [show RankField.stop startM 2=false from rfl,Bool.false_eq_true,ite_false] at t
  unfold regs at ne
  rw [←t] at ne
  rw [opening,advance,regs]
  simp only [Port133.advance,e,read_pair,tail_pair,ne,ite_false]
  rfl

theorem next_iff (s z : State) (e : advance s = (false,z)) :
    arrives s ↔ arrives z := by
  constructor
  · rintro ⟨_|k,h⟩
    · cases h
    · exact ⟨k,by simpa only [walk,e,Bool.false_or] using h⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1,by simpa only [walk,e,Bool.false_or] using h⟩

theorem safe_idle (m : M) (hi : m.h≠2) (sl : 2 ∉ m.s) :
    ¬Hit m (List.replicate (m.s.length+1) 0) := by
  obtain ⟨t,l,h,p⟩ := m
  change h≠2 at hi
  change 2 ∉ l at sl
  induction l generalizing h p with
  | nil => rw [List.replicate_succ,hit_cons];simp [RankField.flag,RankField.legacy,Ranked133.flag,hi,Hit]
  | cons y l ih =>
    have a : y≠2 := by intro e;exact sl (List.mem_cons.mpr (.inl e.symm))
    have b : 2 ∉ l := fun r => sl (List.mem_cons_of_mem _ r)
    rw [List.replicate_succ,hit_cons,man]
    rintro (f|f)
    · exact hi (of_decide_eq_true f)
    · exact ih _ _ a b f

theorem after_epoch {m x w r} (e : Ends m x w r) (h : ¬Hit m w) (n : Nat) :
    arrives ⟨regs n m,x⟩ ↔ arrives ⟨regs (n+1+(exec m w).t) (seed (exec m w).p),n+1+r⟩ := by
  have guide := walking e n
  apply safePrefix _ w.length
  · intro hit
    exact (h (guide.1.mp hit)).elim
  · rw [guide.2]

theorem reaches :
    (arrives first → Gate42.Generated 2) ∧ (RankField.Built 2 → arrives first) := by
  let m := tick startM 2
  let u := List.replicate (m.s.length+1) 0
  have z : Ends m 0 u 0 := idle _
  have go : Ends startM (pair 2 0) (2::u) 0 :=
    Ends.more (m:=startM) (x:=pair 2 0) rfl z
  have alive : 2 ∉ m.h::m.s := by
    have a : 2 ∉ gen 0 1 3 := fun q => by
      have := RankField.gen_high _ _ _ _ q;omega
    have b : 2 ∉ gen 0 1 3 ++ [E 0 0,8] := by simp only [List.mem_append,a,false_or];decide
    have c (l : List Nat) (h : 2 ∉ l) : 2 ∉ (feed 0 l).h :: (feed 0 l).s := by
      cases l with
      | nil => simp [feed]
      | cons => exact h
    unfold m startM
    rw [ax]
    exact c _ b
  have safe : ¬Hit startM (2::u) := by
    rw [hit_cons]
    rintro (h|h)
    · cases h
    · exact safe_idle m (fun e => alive (List.mem_cons.mpr (.inl e.symm)))
        (fun f => alive (List.mem_cons_of_mem _ f)) h
  have high : 6 ≤ (exec m u).p := by
    rw [(z.zero rfl).2]
    change 6 ≤ m.p + RankField.capacity m
    unfold m startM
    rw [ax,RankField.cap_feed,RankField.cash_append,RankField.cash_gen]
    have := RankField.count_pos 3
    omega
  have eq : (exec m u).t=0 := (z.zero rfl).1
  let e : RankField.Epoch := ⟨4,4,(exec m u).p⟩
  have st : e.Stable := ⟨by change 1 ≤ 4;decide,by change 4 ≤ 2*4;decide,
      by change 4 ≤ (exec m u).p;omega,Or.inl ⟨high,Nat.le_refl _⟩⟩
  have link := after_epoch go safe 3
  rw [exec] at link
  change arrives opening ↔ arrives ⟨regs (3+1+(exec m u).t) (seed (exec m u).p),3+1+0⟩ at link
  rw [eq] at link
  change arrives opening ↔ arrives e.entry at link
  rw [←next_iff _ _ opened,link]
  exact RankField.Epoch.regular st

#print axioms reaches
end RankPort

