import Words
namespace CountUp

def good (m : M) := Proof m.t ∧ Proof m.h ∧ ∀ x ∈ m.s, Proof x

theorem good_feed {t l} (a : Proof t) (b : ∀ x ∈ l, Proof x) : good (feed t l) := by
  cases l with
  | nil => exact ⟨a,zproof,by simp [feed]⟩
  | cons x l =>
    exact ⟨a,b x List.mem_cons_self,fun y h => b y (List.mem_cons_of_mem _ h)⟩

theorem gen_good (h u ds e) (x) (hx : x ∈ gen h u ds e) : Proof x := by
  induction ds generalizing h u with
  | nil =>
    rw [gen] at hx
    exact .row (Nat.le_add_right _ _) (List.mem_cons_of_mem _ hx)
  | cons d ds ih =>
    rw [gen] at hx
    exact (List.mem_append.mp hx).elim (ih _ _) (Proof.row (Nat.le_add_right _ _))

theorem good_step {m : M} (g : good m) (c : Cmd) : good (step m c) := by
  obtain ⟨t,h,s⟩ := g
  cases c with
  | man d =>
    rw [step]
    split
    · exact good_feed t s
    · exact ⟨h,t,s⟩
  | mode d =>
    rw [step]
    apply good_feed _ s
    split
    · rename_i eq
      rw [eq] at h
      exact .mp t h
    · exact zproof
  | ax d ds e =>
    rw [step]
    apply good_feed zproof
    intro x hx
    rcases List.mem_append.mp hx with h1|h1
    · exact gen_good _ _ _ _ _ h1
    · rcases List.mem_cons.mp h1 with rfl|h1
      · exact t
      · exact s x h1

theorem good_run {m : M} (g : good m) (w : Word) : good (run m w) := by
  induction w generalizing m with
  | nil => exact g
  | cons c w ih => exact ih (good_step g c)

-- A hit is witnessed by a tag-zero observation. Earlier hits count equally.
def Hit (m : M) (w : Word) := ∃ (v w' : Word) (d : Nat), w = v ++ (.man d :: w') ∧ (run m v).h = 3

theorem hit_sound {m : M} {w} (g : good m) (h : Hit m w) : Proof 3 := by
  obtain ⟨v,_,_,_,hv⟩ := h
  rw [←hv]
  exact (good_run g v).2.1

theorem detects : Proof 3 ↔ ∃ w : Word, ∀ m, Hit m w := by
  constructor
  · intro hp
    obtain ⟨v,hv⟩ := compile hp
    refine ⟨v ++ [.man 1,.man 0], ?_⟩
    rintro ⟨t,s,h,p⟩
    exact ⟨v ++ [.man 1],[],0,by simp,by rw [run_app,hv]; rfl⟩
  · rintro ⟨w,hw⟩
    exact hit_sound (m:=⟨0,[],0,0⟩) ⟨zproof,zproof,by simp⟩ (hw _)

-- Explicit non-reduced emitter. The triple stores the finished list,
-- incremented cache and last accumulated parameter.
def batches (h u : Nat) (ds : List Nat) (e : Nat) (s : List Nat) : List Nat × Nat × Nat :=
 match ds with
 | [] => (last (u+e) h :: (eight 0 h u (u+e) ++ s),h+1,u+e)
 | d::ds => batches (h+1) (u+d) ds e (last (u+d) h :: (eight (ds.length+1) h u (u+d) ++ s))

def after : List Nat × Nat × Nat → M
 | ([],_,_) => ⟨0,[],0,0⟩
 | (t::s,h,u) => feed (if h = I t u then u else 0) s

theorem emitted (h u ds e s) :
    after (batches h u ds e s) = feed 0 (gen h u ds e ++ s) := by
  induction ds generalizing h u s with
  | nil => simp only [batches,gen,after,ite_eq_right (final_ne _ _)]
  | cons d ds ih =>
    rw [batches,ih,gen,List.append_assoc,List.cons_append]

#print axioms detects
#print axioms emitted
end CountUp
