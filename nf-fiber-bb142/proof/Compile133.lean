import Actions133
namespace Ranked133
open Port133
open CountUp (E pair unpair unpair_pair F stack pop_stack inst)
open Gate42 (Generated rX rL dropped)
open Shared (kept chunk word literal)

-- The sweep retains the old top and places the last remaining row in cache.
def nips (l : List Nat) : Word := l.map fun _ => .man 0
theorem discard (t x : Nat) (l r : List Nat) :
    run (feed t (l ++ x :: r)) (nips l) = ⟨t,r,x,0⟩ := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

def sweep : Word := .ax 0 0 :: List.replicate 6 (.man 0)
theorem sweep_ok (t s h p) : ∃ y, run ⟨t,s,h,p⟩ sweep = ⟨0,t::s,y,0⟩ := by
  exact ⟨E 0 h, rfl⟩

def reset : Word := sweep ++ sweep ++ [.mode 0]
theorem reset_ok (t s h p) : run ⟨t,s,h,p⟩ reset = ⟨0,t::s,0,0⟩ := by
  obtain ⟨y,hy⟩ := sweep_ok t s h p
  obtain ⟨z,hz⟩ := sweep_ok 0 (t::s) y 0
  rw [reset,run_app,run_app,hy,hz]
  simp [run, step, feed]

-- After r earlier blocks the cache has increased by r and rank has decreased by r.
theorem select {x a u} (h r : Nat) (e : x ∈ kept a u (h+r+1)) :
    x ∈ gen h u (a+r) := by
  induction r generalizing h with
  | zero =>
    cases a with
    | zero => exact e
    | succ a =>
      rw [Nat.add_zero,gen]
      exact List.mem_append_right _ e
  | succ r ih =>
    rw [Nat.add_succ,gen]
    apply List.mem_append_left
    apply ih
    rwa [show h+1+r+1 = h+(r+1)+1 by omega]

def promote (x : Nat) : Word := sweep ++ [.mode x]
theorem promote_ok (t s h p) : run ⟨t,s,h,p⟩ (promote h) = ⟨h,s,t,0⟩ := by
  rw [promote,run_app,show run ⟨t,s,h,p⟩ sweep = ⟨0,t::s,E 0 h,0⟩ by rfl]
  simp [run,step,feed]

def Builds (x : Nat) := ∃ w : Word, ∀ t s h p, run ⟨t,s,h,p⟩ w = ⟨x,t::s,0,0⟩
theorem compile {x} (hx : Generated x) : Builds x := by
  induction hx with
  | zero => exact ⟨reset,reset_ok⟩
  | row a u c x hc h =>
    obtain ⟨r,rfl⟩ : ∃ r, c = r+1 := ⟨c-1,by omega⟩
    have hs := select (x:=x) (a:=a) (u:=u) 0 r (by rw [Nat.zero_add]; exact (Shared.kept_iff _ _ _ _).mpr h)
    obtain ⟨l,r',eq⟩ := List.append_of_mem hs
    refine ⟨reset ++ [.ax u (a+r)] ++ nips l ++ promote x ++ (.man 0 :: nips (r' ++ [E 0 0])), ?_⟩
    intro t s k p
    rw [run_app, run_app, run_app, run_app, reset_ok]
    change run (run (run (feed 0 (gen 0 (0+u) (a+r) ++ E 0 0::0::t::s)) (nips l)) (promote x)) _ = _
    rw [Nat.zero_add,eq,List.append_assoc,List.cons_append,discard,promote_ok]
    have hd := discard x 0 (r' ++ [E 0 0]) (t::s)
    rw [List.append_assoc] at hd
    exact hd
  | @det a b _ _ g f =>
    obtain ⟨v,hv⟩ := f
    obtain ⟨w,hw⟩ := g
    refine ⟨reset ++ w ++ v ++ [.man 0,.mode b], ?_⟩
    intro t s h p
    rw [run_app,run_app,run_app,reset_ok,hw,hv]
    simp [run,step,feed]

theorem zproof : Safe 0 := .old .zero

theorem good_feed {t l} (a : Safe t) (b : ∀ x ∈ l, Safe x) : good (feed t l) := by
  cases l with
  | nil => exact ⟨a,zproof,by simp [feed]⟩
  | cons x l =>
    exact ⟨a,b x List.mem_cons_self,fun y h => b y (List.mem_cons_of_mem _ h)⟩

theorem gen_good (h u k) (x) (hx : x ∈ gen h u k) : Generated x := by
  induction k generalizing h with
  | zero => exact .row 0 u (h+1) x (Nat.zero_lt_succ _) ((Shared.kept_iff 0 u (h+1) x).mp hx)
  | succ k ih =>
    rw [gen] at hx
    exact (List.mem_append.mp hx).elim (ih _)
      (fun e => Generated.row (k+1) u (h+1) x (Nat.zero_lt_succ _) ((Shared.kept_iff _ _ _ _).mp e))

theorem good_step {m : M} (g : good m) (c : Cmd) : good (step m c) := by
  obtain ⟨t,h,s⟩ := g
  cases c with
  | man d =>
    exact good_feed t s
  | mode d =>
    rw [step]
    apply good_feed _ s
    split
    · rename_i eq
      rw [eq] at h
      exact h.apply t
    · exact zproof
  | ax d k =>
    rw [step]
    apply good_feed zproof
    intro x hx
    rcases List.mem_append.mp hx with h1|h1
    · exact .old (gen_good _ _ _ _ h1)
    · rcases List.mem_cons.mp h1 with rfl|h1
      · exact .header h
      rcases List.mem_cons.mp h1 with rfl|h1
      · exact t
      · exact s x h1

theorem good_run {m : M} (g : good m) (w : Word) : good (run m w) := by
  induction w generalizing m with
  | nil => exact g
  | cons c w ih => exact ih (good_step g c)

theorem hit_sound {m : M} {w} (g : good m) (h : Hit m w) : Generated 2 := by
  obtain ⟨v,_,_,_,hv⟩ := h
  have e := (good_run g v).2.1
  rw [hv] at e
  exact e.even rfl

theorem detects : Generated 2 ↔ ∃ w : Word, ∀ m, Hit m w := by
  constructor
  · intro hp
    obtain ⟨v,hv⟩ := compile hp
    refine ⟨v ++ sweep ++ [.man 0,.man 0], ?_⟩
    rintro ⟨t,s,h,p⟩
    refine ⟨(v ++ sweep) ++ [.man 0],[],0,by simp,?_⟩
    rw [run_app,run_app,hv]
    rfl
  · rintro ⟨w,hw⟩
    exact hit_sound (m:=⟨0,[],0,0⟩) ⟨zproof,zproof,by simp⟩ (hw _)

def rep (m : M) := (m.t,stack m.s,m.h)
theorem actual (h u k t s w) :
    let r := execute h ⟨t,stack s,u,w⟩ k
    finish (h+k+1) r = rep (feed 0 (gen h u k ++ t::s)) ∧ r.w = w := by
  induction k generalizing t s h with
  | zero =>
    simp only [execute,literal,finish,Nat.add_zero,
      ite_eq_right (dropped _ _),pop_stack,feed,gen,rep,and_self]
  | succ k ih =>
    simp only [execute,literal,gen,List.append_assoc,kept,Nat.succ_ne_zero,
      ite_false,List.cons_append]
    rw [show h+(k+1)+1=h+1+k+1 by omega]
    exact ih _ _ _

theorem pop_eq (t l) : pop t (stack l) = pack (feed t l) := by
  simp only [pop,pop_stack,pack,feed]

theorem issue_put (m : M) (c : Cmd) (w : Nat) :
    issue (pack m) (put c w) = (flag m c,pack (step m c),w) := by
  cases c with
  | man d =>
    simp only [put,issue,unpair_pair,flag,step,pack,pop_eq,feed]
    rfl
  | mode d =>
    simp only [put,issue,unpair_pair,flag,step,pack,pop_eq,feed]
  | ax d k =>
    obtain ⟨hf,hw⟩ := actual m.h (m.p+d) k (E 0 m.h) (m.t::m.s) w
    rw [show stack (m.t::m.s) = pair m.t (stack m.s) by rfl] at hf hw
    simp only [put,issue,unpair_pair,flag,step,pack,header,hf,hw,rep,feed]

theorem issue_fetch (m : M) (n : Nat) :
    issue (pack m) n =
    (flag m (fetch n).1,pack (step m (fetch n).1),(fetch n).2) := by
  exact (congrArg (issue (pack m)) (put_fetch n).symm).trans (issue_put _ _ _)

theorem hit_cons (m c w) :
    Hit m (c::w) ↔ flag m c = true ∨ Hit (step m c) w := by
  constructor
  · rintro ⟨_|⟨x,v⟩,r,d,eq,h⟩
    · cases eq
      exact .inl (decide_eq_true h)
    · cases eq
      exact .inr ⟨v,r,d,rfl,h⟩
  · rintro (h|⟨v,r,d,e,h⟩)
    · cases c <;> simp [flag] at h
      exact ⟨[],w,_,rfl,h⟩
    · exact ⟨c::v,r,d,by rw [e]; rfl,h⟩

#print axioms compile
#print axioms detects
#print axioms actual
#print axioms hit_cons
#print axioms issue_fetch
end Ranked133
