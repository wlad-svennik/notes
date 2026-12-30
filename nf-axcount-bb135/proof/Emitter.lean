import Letters
namespace CountUp
structure F where
  t : Nat
  l : Nat
  p : Nat
  w : Nat

def F.push (r : F) (v : Nat) : F := ⟨v,pair r.t r.l,r.p,r.w⟩
def inst (c b : Nat) (r : F) : Letter → F
 | .a => r.push c
 | .b => r.push r.p
 | .c => r.push b
 | .z => r.push 0
 | .s => ⟨I (unpair r.l).1 r.t,(unpair r.l).2,r.p,r.w⟩
 | .i => ⟨r.t+1,r.l,r.p,r.w⟩
 | .f => ⟨r.t,r.l,r.p+(unpair r.w).1,(unpair r.w).2⟩

def stack : List Nat → Nat
 | [] => 0
 | x::l => pair x (stack l)

theorem pop_stack (l : List Nat) :
    unpair (stack l) = (l.headD 0, stack l.tail) := by
  cases l with
  | nil => rfl
  | cons x l => exact unpair_pair _ _

theorem one_batch (c b t s u d w) :
    source.foldl (inst c b) ⟨t,stack s,u,pair d w⟩ =
    ⟨last (u+d) b, stack (eight c b u (u+d) ++ t::s),u+d,w⟩ := by
  simp only [source,row0,row1,row2,row3,row4,row5,row6,row7,row8,List.foldl_append,
    List.foldl_cons,List.foldl_nil,inst,F.push,unpair_pair]
  rfl

def execute (h : Nat) (r : F) : Nat → F
 | 0 => source.foldl (inst 0 h) r
 | k+1 => execute (h+1) (source.foldl (inst (k+1) h) r) k

def finish (cache : Nat) (r : F) : Nat × Nat × Nat :=
  (if cache = I r.t r.p then r.p else 0, (unpair r.l).2, (unpair r.l).1)

def rep (m : M) := (m.t,stack m.s,m.h)

theorem actual (h u ds e t s w) :
    let r := execute h ⟨t,stack s,u,fields ds (pair e w)⟩ ds.length
    finish (h+ds.length+1) r = rep (feed 0 (gen h u ds e ++ t::s)) ∧ r.w = w := by
  induction ds generalizing t s h u with
  | nil =>
    simp only [List.length_nil,execute,fields,one_batch,finish,Nat.add_zero,
      ite_eq_right (final_ne _ _),pop_stack,feed,gen,rep,and_self]
  | cons d ds ih =>
    simp only [List.length_cons,execute,fields,one_batch,gen,List.append_assoc,List.cons_append]
    rw [show h+(ds.length+1)+1=h+1+ds.length+1 by omega]
    exact ih _ _ _ _
#print axioms one_batch
#print axioms actual
end CountUp
