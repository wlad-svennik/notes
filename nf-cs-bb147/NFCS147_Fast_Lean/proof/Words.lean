import Std

/- Pure NF probe156 count-up search. Command semantics after the arithmetic reductions.
   Standalone Lean 4.35.0. -/
namespace CountUp
def pair (x y : Nat) := (x + y) * (x + y + 1) / 2 + y
def I (x y : Nat) := 2 * pair y x
def E (x y : Nat) := I x y + 1
abbrev J := 0
abbrev S := 1
abbrev K (x : Nat) := E x x + 1
abbrev D (x y : Nat) := E (E J (K x)) y
def last (a b : Nat) :=
  I (E (E b (E a b + 1)) (E a (E a b + 1))) (E a b)
def eight (c b u a : Nat) :=
  [ I (I (E (D b a) b) (E (D b b) b)) (E a b),
    I (E a c) (E (E c b) (E a b)),
    I (E c b) (E (E a c) (E a b)),
    E (E (E (E S c) a) b) (E (E c (K b)) (E a b)),
    I (E a b) (I (E a c) (E c b)),
    E (E (K b) a) b, 0,
    I (I (I c u) a) (I (I a c) (I b c)) ]
inductive Proof : Nat → Prop where
 | row {x c b u a} (le : u ≤ a) (h : x ∈ last a b :: eight c b u a) : Proof x
 | mp {x y} : Proof x → Proof (I x y) → Proof y

theorem zproof : Proof 0 := .row (Nat.le_refl 0) (c:=0) (b:=0) (by simp [eight])

-- The last comparison after an AX always fails.
theorem le_right (x y : Nat) : 2 * y ≤ I x y := by
  unfold I pair
  by_cases hz : y+x=0
  · omega
  have h := Nat.le_mul_of_pos_right (y+x) (show 0 < y+x by omega)
  rw [Nat.mul_add (y+x) (y+x) 1,Nat.mul_one]
  omega

theorem le_left (x y : Nat) : 2 * x ≤ I x y := by
  unfold I pair
  omega

theorem final_ne (a b : Nat) : b + 1 ≠ I (last a b) a := by
  have t : b + 1 ≤ last a b := by
    unfold last
    apply Nat.le_trans _ (le_right _ _)
    have := le_right a b
    unfold E
    omega
  have := le_left (last a b) a
  omega

structure M where
  t : Nat
  s : List Nat
  h : Nat
  p : Nat

inductive Cmd where
 | man (d : Nat)
 | mode (d : Nat)
 | ax (d : Nat) (deltas : List Nat) (finalDelta : Nat)

-- A batch with a nonempty field tail is retained in full.
-- At the end of emission, drop the final witness formula.
def gen (h u : Nat) (ds : List Nat) (e : Nat) : List Nat :=
  match ds with
  | [] => eight 0 h u (u+e)
  | d :: l => gen (h+1) (u+d) l e ++ last (u+d) h :: eight (l.length+1) h u (u+d)

def feed (t : Nat) (l : List Nat) : M := ⟨t,l.tail,l.headD 0,0⟩
def step (m : M) : Cmd → M
 | .man d => if m.p+d = 0 then feed m.t m.s else ⟨m.h,m.s,m.t,m.p+d-1⟩
 | .mode d => feed (if m.h = I m.t (m.p+d) then m.p+d else 0) m.s
 | .ax d ds e => feed 0 (gen m.h (m.p+d) ds e ++ m.t :: m.s)

abbrev Word := List Cmd
def run (m : M) : Word → M
 | [] => m
 | c :: w => run (step m c) w

@[simp] theorem run_app (m : M) (v w : Word) :
    run m (v ++ w) = run (run m v) w := by
  induction v generalizing m with
  | nil => rfl
  | cons _ _ ih => exact ih _

def nips (l : List Nat) : Word := l.map fun _ => .man 0
theorem discard (t x : Nat) (l r : List Nat) :
    run (feed t (l ++ x :: r)) (nips l) = ⟨t,r,x,0⟩ := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

def sweep : Word := .ax 0 [] 0 :: List.replicate 7 (.man 0)
theorem sweep_ok (t s h p) : ∃ y, run ⟨t,s,h,p⟩ sweep = ⟨0,t::s,y,0⟩ := by
  exact ⟨I (I (I 0 p) p) (I (I p 0) (I h 0)), rfl⟩

def reset : Word := sweep ++ sweep ++ [.mode 0]
theorem reset_ok (t s h p) : run ⟨t,s,h,p⟩ reset = ⟨0,t::s,0,0⟩ := by
  obtain ⟨y,hy⟩ := sweep_ok t s h p
  obtain ⟨z,hz⟩ := sweep_ok 0 (t::s) y 0
  rw [reset,run_app,run_app,hy,hz]
  simp [run, step, feed]

theorem prefix_gen (b u x : Nat) (ds : List Nat) (e : Nat) (hit : x ∈ gen b u ds e) :
    ∃ as', x ∈ gen 0 u as' e := by
  suffices ∀ (h n : Nat), ∀ es : List Nat, x ∈ gen (h+n) u es e → ∃ a, x ∈ gen h u a e from
    this 0 b ds (by simpa using hit)
  intro h n
  induction n generalizing h with
  | zero => exact fun es k => ⟨es,k⟩
  | succ n ih =>
    intro es k
    obtain ⟨l,hl⟩ := ih (h+1) es (by rw [show h + 1 + n = h + (n+1) by omega]; exact k)
    exact ⟨0::l,by rw [gen]; exact List.mem_append_left _ hl⟩

theorem select {x c b u a : Nat} (le : u ≤ a) (h : x ∈ last a b :: eight c b u a) :
    ∃ ds e, x ∈ gen 0 u ds e := by
  have hv : u+(a-u)=a := by omega
  cases c with
  | succ k =>
    have hs : x ∈ gen b u ((a-u)::List.replicate k 0) 0 := by
      rw [gen,hv,List.length_replicate]
      exact List.mem_append_right _ h
    obtain ⟨l,p⟩ := prefix_gen _ _ _ _ _ hs
    exact ⟨l,0,p⟩
  | zero =>
    rcases List.mem_cons.mp h with rfl|h
    · have hs : last a b ∈ gen b u [a-u] 0 := by simp [gen,hv]
      obtain ⟨l,p⟩ := prefix_gen _ _ _ _ _ hs
      exact ⟨l,0,p⟩
    · have hs : x ∈ gen b u [] (a-u) := by rw [gen,hv]; exact h
      obtain ⟨l,p⟩ := prefix_gen _ _ _ _ _ hs
      exact ⟨l,a-u,p⟩

def Builds (x : Nat) := ∃ w : Word, ∀ t s h p, run ⟨t,s,h,p⟩ w = ⟨x,t::s,0,0⟩
theorem compile {x} (hx : Proof x) : Builds x := by
  induction hx with
  | @row x c b u a le h =>
    obtain ⟨ds,e,hs⟩ := select le h
    obtain ⟨l,r,eq⟩ := List.append_of_mem hs
    refine ⟨reset ++ [.ax u ds e] ++ nips l ++ [.man 1] ++ (.man 0 :: nips r), ?_⟩
    intro t s k p
    rw [run_app, run_app, run_app, run_app, reset_ok]
    change run (run (run (feed 0 (gen 0 (0+u) ds e ++ 0::t::s)) (nips l)) [.man 1]) _ = _
    rw [Nat.zero_add,eq,List.append_assoc,List.cons_append,discard]
    exact discard x 0 r (t::s)
  | @mp a b _ _ f g =>
    obtain ⟨v,hv⟩ := f
    obtain ⟨w,hw⟩ := g
    refine ⟨reset ++ v ++ w ++ [.man 0,.man 1,.mode b], ?_⟩
    intro t s h p
    rw [run_app,run_app,run_app,reset_ok,hv,hw]
    simp [run,step,feed]

#print axioms final_ne
#print axioms compile
end CountUp
