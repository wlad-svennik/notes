import Gate45
import Chain145

namespace Gate45
open Rising Rising145 Loose

def pairAt (i : Nat) : Pos × Pos :=
  (⟨(CountUp.unpair i).1+1,Nat.succ_pos _⟩,⟨(CountUp.unpair i).2+1,Nat.succ_pos _⟩)

theorem covers (a b : Pos) : ∃ i, pairAt i = (a,b) := by
  rcases a with ⟨a,h⟩
  rcases b with ⟨b,k⟩
  refine ⟨CountUp.pair (a-1) (b-1),?_⟩
  apply Prod.ext <;> apply Subtype.ext <;> simp only [pairAt,CountUp.unpair_pair] <;> omega

/-- The separated quotient satisfies all splits simultaneously. -/
theorem universal (no : ¬Generated 2) :
    ∃ w : Stage sig, ∀ a b, Split sig w.rel a b := by
  obtain ⟨r,c,e,sep,_⟩ := complete no []
  let v : Stage sig := ⟨r,c,e,sep⟩
  exact ⟨v.union pairAt,v.total pairAt covers⟩

#check @universal
#print axioms universal
end Gate45
