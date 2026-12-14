import ReleaseCertificates

namespace FieldBounds
open CommandCertificateBounds
open Port133
open Ranked133
open CountUp (E pair unpair stack)
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-- All natural-number fields in the finite derivation are bounded. -/
def Fields {n} : Derivation n → Nat → Prop
  | .seed, _ => True
  | .row a b c n _ _, F => a ≤ F ∧ b ≤ F ∧ c ≤ F ∧ n ≤ F
  | @Derivation.det a b p q, F => a ≤ F ∧ b ≤ F ∧ Fields p F ∧ Fields q F

def Small (n budget F : Nat) : Prop :=
  ∃ d : Derivation n, d.nodes ≤ budget ∧ Fields d F

inductive Safe (budget F : Nat) : Nat → Prop
  | old {n} : Small n budget F → Safe budget F n
  | header {n} : Safe budget F n → Safe budget F (E 0 n)

def Good (budget F : Nat) (m : M) : Prop :=
  Safe budget F m.t ∧ Safe budget F m.h ∧ ∀ x ∈ m.s, Safe budget F x

theorem Small.mono {n a b F} (h : Small n a F) (le : a ≤ b) : Small n b F := by
  obtain ⟨d,hd,hf⟩ := h
  exact ⟨d,Nat.le_trans hd le,hf⟩

theorem Safe.mono {n a b F} (h : Safe a F n) (le : a ≤ b) : Safe b F n := by
  induction h with
  | old h => exact .old (h.mono le)
  | header _ ih => exact .header ih

theorem Safe.even {n budget F} (h : Safe budget F n) (even : n%2=0) :
    Small n budget F := by
  cases h with
  | old h => exact h
  | @header n h => have odd := (Cascade.unE 0 n).2.2; omega

theorem Safe.apply {a b budget F}
    (imp : Safe budget F (E a b)) (ant : Safe budget F a)
    (ha : a ≤ F) (hb : b ≤ F) : Safe (2*budget+1) F b := by
  generalize eq : E a b = n at imp
  cases imp with
  | old hp =>
    rw [←eq] at hp
    obtain ⟨p,hp,hfp⟩ := hp
    obtain ⟨q,hq,hfq⟩ := ant.even (Ranked133.shape (Ranked133.horn p.sound)).1
    exact .old ⟨.det p q,by simp only [Derivation.nodes]; omega,ha,hb,hfp,hfq⟩
  | @header n h =>
    have hb' := (Cascade.unE a b).2.1
    rw [eq,(Cascade.unE 0 n).2.1] at hb'
    exact hb' ▸ h.mono (by omega)

theorem Good.mono {m : M} {a b F} (g : Good a F m) (le : a ≤ b) : Good b F m :=
  ⟨g.1.mono le,g.2.1.mono le,fun x hx => (g.2.2 x hx).mono le⟩

theorem seed {budget F} (one : 1 ≤ budget) : Safe budget F 0 :=
  .old ⟨.seed,one,True.intro⟩

theorem feed_good {budget F t} {l : List Nat} (one : 1 ≤ budget)
    (top : Safe budget F t) (stack : ∀ x ∈ l, Safe budget F x) :
    Good budget F (feed t l) := by
  cases l with
  | nil => exact ⟨top,seed one,by simp [feed]⟩
  | cons x xs => exact ⟨top,stack x List.mem_cons_self,
      fun y hy => stack y (List.mem_cons_of_mem _ hy)⟩

theorem gen_parameters (h u k n : Nat) (member : n ∈ gen h u k) :
    ∃ a c, a ≤ k ∧ 0 < c ∧ c ≤ h+k+1 ∧ n ∈ Gate42.kept a u c := by
  induction k generalizing h with
  | zero => exact ⟨0,h+1,Nat.le_refl _,Nat.zero_lt_succ _,by omega,member⟩
  | succ k ih =>
    rw [gen] at member
    rcases List.mem_append.mp member with left | right
    · obtain ⟨a,c,ha,hc,hcb,mem⟩ := ih (h+1) left
      exact ⟨a,c,by omega,hc,by omega,mem⟩
    · exact ⟨k+1,h+1,Nat.le_refl _,Nat.zero_lt_succ _,by omega,right⟩

theorem gen_small {h u k n F} (member : n ∈ gen h u k)
    (hk : k ≤ F) (hu : u ≤ F) (hc : h+k+1 ≤ F) (hn : n ≤ F) :
    Small n 1 F := by
  obtain ⟨a,c,ha,hcp,hcb,hm⟩ := gen_parameters h u k n member
  exact ⟨.row a u c n hcp hm,Nat.le_refl _,Nat.le_trans ha hk,hu,Nat.le_trans hcb hc,hn⟩

/-- Bounds needed at one concrete command, including its emitted rows. -/
def CommandBound (F : Nat) (m : M) : Cmd → Prop
  | .man _ => True
  | .mode d => m.t ≤ F ∧ m.p+d ≤ F
  | .ax d k => k ≤ F ∧ m.p+d ≤ F ∧ m.h+k+1 ≤ F ∧
      ∀ x ∈ gen m.h (m.p+d) k, x ≤ F

theorem good_step {m : M} {budget F} (one : 1 ≤ budget) (g : Good budget F m)
    (cmd : Cmd) (cb : CommandBound F m cmd) :
    Good (nextBudget budget cmd) F (step m cmd) := by
  obtain ⟨top,cache,stk⟩ := g
  cases cmd with
  | man d => exact feed_good one top stk
  | mode d =>
    rw [step]
    apply feed_good (by simp [nextBudget])
    · split
      · rename_i eq
        rw [eq] at cache
        exact cache.apply top cb.1 cb.2
      · exact seed (by simp [nextBudget])
    · intro x hx
      exact (stk x hx).mono (by simp only [nextBudget]; omega)
  | ax d k =>
    rw [step]
    apply feed_good one (seed one)
    intro x hx
    rcases List.mem_append.mp hx with emitted | previous
    · exact .old ((gen_small emitted cb.1 cb.2.1 cb.2.2.1 (cb.2.2.2 x emitted)).mono one)
    · rcases List.mem_cons.mp previous with rfl | previous
      · exact .header cache
      rcases List.mem_cons.mp previous with rfl | previous
      · exact top
      · exact stk x previous

/-- Bound on the actual physical register encoding of a Port state. -/
def StateBound (B : Nat) (s : State) : Prop := ∀ j, (Micro.proj s).2 j ≤ B

theorem state_t {B s} (h : StateBound B s) : s.r.t ≤ B := h 1
theorem state_h {B s} (h : StateBound B s) : s.r.h ≤ B := h 4
theorem state_l {B s} (h : StateBound B s) : s.r.l ≤ B := h 6
theorem state_p {B s} (h : StateBound B s) : s.r.p ≤ B := h 3
theorem state_w {B s} (h : StateBound B s) : s.w ≤ B := h 7


theorem member_stack {l : List Nat} {x : Nat} (mem : x ∈ l) : x ≤ stack l := by
  induction l with
  | nil => cases mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst x
      exact CountUp.left_le _ _
    · exact Nat.le_trans (ih tail) (CountUp.right_le _ _)

theorem feed_member (epoch t : Nat) {l : List Nat} {x : Nat} (mem : x ∈ l) :
    x ≤ (regs epoch (feed t l)).h ∨ x ≤ (regs epoch (feed t l)).l := by
  cases l with
  | nil => cases mem
  | cons y ys =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst x
      exact .inl (Nat.le_refl _)
    · exact .inr (member_stack (List.mem_append_left _ tail))

theorem ax_output (epoch : Nat) (m : M) (w d k : Nat)
    (decoded : (fetch w).1 = .ax d k) :
    (advance ⟨regs epoch m,w⟩).2.r = regs epoch (step m (.ax d k)) := by
  have transported := Ranked133.transported epoch m (.ax d k)
  simp only [stop, Bool.false_eq_true, ite_false] at transported
  simp only [advance, regs, issue_fetch, decoded]
  rw [transported]
  have live := Ranked133.live epoch (step m (.ax d k))
  change (pack (carry epoch (step m (.ax d k)))).l ≠ 0 at live
  rw [ite_eq_right live]

theorem fetch_ax_bounds {w d k : Nat} (h : (fetch w).1 = .ax d k) :
    k ≤ w ∧ d ≤ w := by
  have e := put_fetch w
  rw [h] at e
  change pair (k+2) (pair d (fetch w).2) = w at e
  have a := CountUp.left_le (k+2) (pair d (fetch w).2)
  have b := CountUp.right_le (k+2) (pair d (fetch w).2)
  have c := CountUp.left_le d (fetch w).2
  omega

theorem fetch_mode_bound {w d : Nat} (h : (fetch w).1 = .mode d) : d ≤ w := by
  have e := put_fetch w
  rw [h] at e
  change pair 1 (pair d (fetch w).2) = w at e
  have b := CountUp.right_le 1 (pair d (fetch w).2)
  have c := CountUp.left_le d (fetch w).2
  omega

/-- Actual input and output register bounds control every stored row field. -/
theorem actual_command_bound (B epoch : Nat) (m : M) (w : Nat)
    (before : StateBound B ⟨regs epoch m,w⟩)
    (after : StateBound B (advance ⟨regs epoch m,w⟩).2) :
    CommandBound (2*B+1) m (fetch w).1 := by
  have ht : m.t ≤ B := state_t before
  have hp : m.p ≤ B := state_p before
  have hh : m.h ≤ B := state_h before
  have hw : w ≤ B := state_w before
  cases decoded : (fetch w).1 with
  | man d => trivial
  | mode d =>
    have hd := fetch_mode_bound decoded
    exact ⟨by omega,by omega⟩
  | ax d k =>
    have ⟨hk,hd⟩ := fetch_ax_bounds decoded
    refine ⟨by omega,by omega,by omega,?_⟩
    intro x hx
    have mem := feed_member epoch 0
      (List.mem_append_left (E 0 m.h :: m.t :: m.s) hx)
    have ah := state_h after
    have al := state_l after
    rw [ax_output epoch m w d k decoded] at ah al
    change (step m (.ax d k)).h ≤ B at ah
    change (regs epoch (feed 0 (gen m.h (m.p+d) k ++ E 0 m.h :: m.t :: m.s))).l ≤ B at al
    rcases mem with mh | ml
    · change x ≤ (step m (.ax d k)).h at mh
      omega
    · omega


def PortGood (budget F : Nat) (s : State) : Prop :=
  ∃ epoch, ∃ m : M, s.r = regs epoch m ∧ Good budget F m

theorem seed_good (budget F p) (one : 1 ≤ budget) : Good budget F ⟨0,[],0,p⟩ :=
  ⟨seed one,seed one,by simp⟩

theorem advance_good {budget B : Nat} {s : State} (one : 1 ≤ budget)
    (good : PortGood budget (2*B+1) s)
    (before : StateBound B s) (after : StateBound B (advance s).2) :
    PortGood (2*budget+1) (2*B+1) (advance s).2 := by
  obtain ⟨epoch,m,eq,gm⟩ := good
  obtain ⟨r,cursor⟩ := s
  simp only at eq
  subst r
  let cmd := (fetch cursor).1
  have transported := Ranked133.transported epoch m cmd
  have gs : Good (2*budget+1) (2*B+1) (step m cmd) := by
    apply (good_step one gm cmd (actual_command_bound B epoch m cursor before after)).mono
    cases cmd <;> simp only [nextBudget] <;> omega
  by_cases stopped : stop m cmd = true
  · simp only [stopped,ite_true] at transported
    refine ⟨epoch+1,⟨0,[],0,(step m cmd).p⟩,?_,seed_good _ _ _ (by omega)⟩
    simp only [advance,regs,issue_fetch]
    rw [transported.1,ite_eq_left rfl,transported.2.1,transported.2.2]
    rfl
  · have running : stop m cmd = false := Bool.eq_false_iff.mpr stopped
    simp only [running,Bool.false_eq_true,ite_false] at transported
    refine ⟨epoch,step m cmd,?_,gs⟩
    simp only [advance,regs,issue_fetch]
    rw [transported]
    have live := Ranked133.live epoch (step m cmd)
    change (pack (carry epoch (step m cmd))).l ≠ 0 at live
    rw [ite_eq_right live]

theorem flag_certificate {budget F} {s : State} (good : PortGood budget F s)
    (hit : (advance s).1 = true) : Small 2 budget F := by
  obtain ⟨epoch,m,eq,gm⟩ := good
  obtain ⟨r,cursor⟩ := s
  simp only at eq
  subst r
  rw [PortCertificateBounds.issue_flag] at hit
  cases hc : (fetch cursor).1 with
  | man d =>
    simp only [hc,flag,decide_eq_true_eq] at hit
    have safe := gm.2.1
    rw [hit] at safe
    exact safe.even (by decide)
  | mode d => simp [hc,flag] at hit
  | ax d k => simp [hc,flag] at hit

theorem walk_certificate {budget B} {s : State} (one : 1 ≤ budget)
    (good : PortGood budget (2*B+1) s) (k : Nat)
    (bounds : ∀ i, i < k → StateBound B (Port133.walk s i).2)
    (hit : (Port133.walk s k).1 = true) : Small 2 (bound budget k) (2*B+1) := by
  induction k generalizing s budget with
  | zero => cases hit
  | succ k ih =>
    by_cases first : (advance s).1 = true
    · exact (flag_certificate good first).mono
        (PortCertificateBounds.budget_le_bound budget (k+1))
    · have first_false : (advance s).1 = false := Bool.eq_false_iff.mpr first
      simp only [Port133.walk,first_false,Bool.false_or] at hit
      have kp : 0 < k := by
        cases k with
        | zero => cases hit
        | succ k => exact Nat.zero_lt_succ _
      have next_good := advance_good one good (bounds 0 (by omega)) (bounds 1 (by omega))
      have next_bounds : ∀ i, i < k → StateBound B (Port133.walk (advance s).2 i).2 := by
        intro i hi
        exact bounds (i+1) (by omega)
      have result := ih (by omega) next_good next_bounds hit
      simpa only [bound_succ] using result

theorem fresh_good (F : Nat) : PortGood 1 F Firn133.fresh :=
  ⟨2,initial,rfl,seed_good 1 F 0 (by decide)⟩

theorem fresh_certificate (B k : Nat)
    (bounds : ∀ i, i < k → StateBound B (Port133.walk Firn133.fresh i).2)
    (hit : (Port133.walk Firn133.fresh k).1 = true) :
    ∃ d : Derivation 2, d.nodes ≤ 2^(k+1)-1 ∧ Fields d (2*B+1) := by
  obtain ⟨d,hd,hf⟩ := walk_certificate (by decide) (fresh_good _) k bounds hit
  exact ⟨d,by simpa [bound,Nat.pow_succ,Nat.mul_comm] using hd,hf⟩

theorem frame_certificate (l : List Nat) (h w B k : Nat)
    (entry : w=1 ∨ w=0 ∧ h≠2) (safe : 2 ∉ l)
    (bounds : ∀ i, i < k → StateBound B (Port133.walk (Firn133.frame l h w) i).2)
    (hit : (Port133.walk (Firn133.frame l h w) k).1 = true) :
    ∃ d : Derivation 2, d.nodes ≤ 2^(k+1)-1 ∧ Fields d (2*B+1) := by
  induction l generalizing h w k with
  | nil =>
    cases k with
    | zero => cases hit
    | succ k =>
      simp only [Port133.walk,Firn133.reset h w entry,Bool.false_or] at hit
      have next_bounds : ∀ i, i < k → StateBound B (Port133.walk Firn133.fresh i).2 := by
        intro i hi
        have hb := bounds (i+1) (by omega)
        simpa only [Port133.walk,Firn133.reset h w entry] using hb
      obtain ⟨d,hd,hf⟩ := fresh_certificate B k next_bounds hit
      exact ⟨d,Nat.le_trans hd (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide) (by omega)) 1),hf⟩
  | cons a l ih =>
    have ne : a ≠ 2 := by
      intro eq
      exact safe (List.mem_cons.mpr (.inl eq.symm))
    have tail_safe : 2 ∉ l := fun member => safe (List.mem_cons_of_mem _ member)
    cases k with
    | zero => cases hit
    | succ k =>
      simp only [Port133.walk,Firn133.step a l h w entry,Bool.false_or] at hit
      have next_bounds : ∀ i, i < k →
          StateBound B (Port133.walk (Firn133.frame l a 0) i).2 := by
        intro i hi
        have hb := bounds (i+1) (by omega)
        simpa only [Port133.walk,Firn133.step a l h w entry] using hb
      obtain ⟨d,hd,hf⟩ := ih a 0 k (.inr ⟨rfl,ne⟩) tail_safe next_bounds hit
      exact ⟨d,Nat.le_trans hd (Nat.sub_le_sub_right
        (Nat.pow_le_pow_right (by decide) (by omega)) 1),hf⟩

theorem first_certificate (B k : Nat)
    (bounds : ∀ i, i < k → StateBound B (Port133.walk first i).2)
    (hit : (Port133.walk first k).1 = true) :
    ∃ d : Derivation 2, d.nodes ≤ 2^(k+1)-1 ∧ Fields d (2*B+1) := by
  rw [Firn133.aligned] at hit bounds
  exact frame_certificate _ _ _ B k (.inl rfl) Firn133.safe bounds hit


theorem first_hit (s : State) (n : Nat) (hit : (Port133.walk s n).1 = true) :
    ∃ k, k ≤ n ∧ (Port133.walk s k).1 = true ∧
      ∀ i, i < k → (Port133.walk s i).1 = false := by
  induction n generalizing s with
  | zero => cases hit
  | succ n ih =>
    by_cases flag : (advance s).1 = true
    · refine ⟨1,by omega,by simp only [Port133.walk,flag,Bool.true_or],?_⟩
      intro i hi
      have eq : i = 0 := by omega
      subst i
      rfl
    · have no : (advance s).1 = false := Bool.eq_false_iff.mpr flag
      simp only [Port133.walk,no,Bool.false_or] at hit
      obtain ⟨k,hk,detected,earlier⟩ := ih (advance s).2 hit
      refine ⟨k+1,by omega,by simp only [Port133.walk,detected,Bool.or_true],?_⟩
      intro i hi
      cases i with
      | zero => rfl
      | succ i => simp only [Port133.walk,no,earlier i (by omega),Bool.false_or]

/-- From physical halting time to a tree whose numerical fields, not just
its node count, have a concrete bound. -/
theorem physical_fields (t B : Nat) (initial_bound : StateBound B first)
    (halt : (Boot.run t Wall.blank).q = Wall.terminal) :
    ∃ d : Derivation 2, d.nodes ≤ 2^(t+2)-1 ∧ Fields d (2*(B+t+1)+1) := by
  obtain ⟨n,hn,hit⟩ := PhysicalCertificateBounds.physical_to_port t halt
  obtain ⟨k,hk,detected,earlier⟩ := first_hit first n hit
  have bounds : ∀ i, i < k → StateBound (B+t+1) (Port133.walk first i).2 := by
    intro i hi
    exact PhysicalCertificateBounds.physical_prefix_register_bound t i B
      initial_bound halt (earlier i hi)
  obtain ⟨d,hd,hf⟩ := first_certificate (B+t+1) k bounds detected
  exact ⟨d,Nat.le_trans hd (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (by omega)) 1),hf⟩

def stateSum (s : State) : Nat := s.r.t+s.r.l+s.r.h+s.r.p+s.w+1

theorem stateSum_bound (s : State) : StateBound (stateSum s) s := by
  intro j
  obtain ⟨j,hj⟩ := j
  have choices : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [Micro.proj,Micro.toRegs,Micro.mem,Micro.loc,Micro.get,stateSum]
  all_goals omega

/-- One fixed natural number determined entirely by the published startup. -/
def initialBound : Nat := stateSum first

theorem initial_bound : StateBound initialBound first := stateSum_bound first

theorem stateSum_positive (s : State) : 0 < stateSum s := Nat.zero_lt_succ _

theorem initialBound_positive : 0 < initialBound := stateSum_positive first

theorem fields_le {n F} (d : Derivation n) (hf : Fields d F) (two : 2 ≤ F) :
    ∀ x ∈ (ReleaseCertificates.erase d).fields, x ≤ F := by
  induction d with
  | seed =>
    intro x hx
    simp only [ReleaseCertificates.erase,ReleaseCertificates.Certificate.fields,
      List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  | row a b c n hp hm =>
    intro x hx
    simp only [ReleaseCertificates.erase,ReleaseCertificates.Certificate.fields,
      List.mem_cons,List.not_mem_nil,or_false] at hx
    obtain ⟨ha,hb,hc,hn⟩ := hf
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega
  | @det a b p q ihp ihq =>
    intro x hx
    simp only [ReleaseCertificates.erase,ReleaseCertificates.Certificate.fields,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    obtain ⟨ha,hb,hp,hq⟩ := hf
    rcases hx with ((rfl|rfl|rfl)|hx)|hx
    · exact two
    · exact ha
    · exact hb
    · exact ihp hp x hx
    · exact ihq hq x hx

/-- Full checked finite certificate with explicit bounds on every field. -/
theorem physical_checked (t : Nat)
    (halt : (Boot.run t Wall.blank).q = Wall.terminal) :
    ∃ d : ReleaseCertificates.Certificate,
      d.check = some 2 ∧ d.nodes ≤ 2^(t+2)-1 ∧
      d.fields.length ≤ 5*(2^(t+2)-1) ∧
      ∀ x ∈ d.fields, x ≤ 2*(initialBound+t+1)+1 := by
  obtain ⟨d,hd,hf⟩ := physical_fields t initialBound initial_bound halt
  refine ⟨ReleaseCertificates.erase d,ReleaseCertificates.erase_checked d,?_,?_,?_⟩
  · simpa only [ReleaseCertificates.erase_nodes] using hd
  · exact Nat.le_trans (ReleaseCertificates.Certificate.fields_length _)
      (Nat.mul_le_mul_left _ (by simpa only [ReleaseCertificates.erase_nodes] using hd))
  · exact fields_le d hf (by have := initialBound_positive; omega)

#print axioms good_step
#print axioms physical_checked
#print axioms first_certificate
#print axioms actual_command_bound
end FieldBounds
