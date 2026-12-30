import Graph
namespace Wall
open Unary

abbrev State := Nat × Regs

def walk (g : Graph) : Nat → State → State
 | 0,s => s
 | k+1,s => walk g k (next g s)

def Hit (g : Graph) (s : State) : Prop := ∃ n, (walk g n s).1 = g.halt

theorem complete {g : Graph} (hg : Closed g) {s : State} {a : Cell} {p : Nat}
    (e : active g s.1 s.2 p a) (h : Hit g s) : stop a := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing a p s with
  | zero =>
    change s.1 = g.halt at hn
    rw [active, ite_eq_left hn] at e
    exact e
  | succ n ih =>
    by_cases eq : s.1 = g.halt
    · rw [active,ite_eq_left eq] at e
      exact e
    obtain ⟨b,p',u,v⟩ := advance hg s e eq
    have g' : Go a b := by
      intro a0
      obtain ⟨n,_,t,h⟩ := u a0
      exact ⟨n,t,h⟩
    exact earlier g' [] .stop (ih (s:=next g s) v hn)

theorem live {g : Graph} {s : State} {a : Cell} {p : Nat}
    (e : active g s.1 s.2 p a) (h : ¬Hit g s) : a.q ≠ @@STATES@@ := by
  have ne : s.1 ≠ g.halt := fun he => h ⟨0,he⟩
  rw [active,ite_eq_right ne] at e
  obtain ⟨m,t,u⟩ := e.2.2 0
  intro halt
  rw [absorbed (s:=lift a 0) halt] at u
  have q : a.q=(g.node s.1).sel := congrArg Boot.Ray.q u
  have j := (g.node s.1).j.isLt
  unfold Node.sel selector base at q
  split at q <;> omega

theorem remains {g : Graph} (hg : Closed g) {s : State} {a : Cell} {p : Nat}
    (e : active g s.1 s.2 p a) (h : ¬Hit g s) (x : Int) (n : Nat) :
    (Boot.run n (lift a x)).q ≠ @@STATES@@ := by
  let rel : State → Cell → Prop := fun t b => ¬Hit g t ∧ ∃ k, active g t.1 t.2 k b
  apply simulation rel (next g) _ _ s a ⟨h,p,e⟩ x n
  · rintro t b ⟨nh,k,v⟩
    have ne : t.1 ≠ g.halt := fun he => nh ⟨0,he⟩
    obtain ⟨c,u,hp,f⟩ := advance hg t v ne
    refine ⟨c,hp,?_,u,f⟩
    rintro ⟨l,r⟩
    exact nh ⟨l+1,r⟩
  · rintro t b ⟨nh,k,v⟩
    exact live (s:=t) v nh

theorem trace_iff {g : Graph} (hg : Closed g) {s : State} {a : Cell} {p : Nat}
    (e : active g s.1 s.2 p a) (x : Int) :
    (∃ n, (Boot.run n (lift a x)).q = @@STATES@@) ↔ Hit g s := by
  constructor
  · rintro ⟨n,hn⟩
    exact Classical.byContradiction fun h => remains (s:=s) hg e h x n hn
  · intro h
    exact complete hg e h x
#print axioms trace_iff
end Wall
