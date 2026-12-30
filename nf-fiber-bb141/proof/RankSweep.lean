import RankOps
namespace RankField
open CountUp (E)
open Ranked133 (M gen feed)
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def pass (n : Nat) : Script := List.replicate n 0
def skip (n : Nat) : Script := List.replicate n 1
def cash (l : List Nat) : Nat := (l.map gain).sum
@[simp] theorem cash_cons (x : Nat) (l : List Nat) : cash (x::l) = gain x + cash l := rfl
@[simp] theorem cash_nil : cash [] = 0 := rfl
@[simp] theorem cash_append (l r : List Nat) : cash (l ++ r) = cash l + cash r := by
  simp [cash]
theorem cash_high {l : List Nat} (hi : ∀ x ∈ l, 3 ≤ x) : cash l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [cash_cons,gain_high (hi x List.mem_cons_self),ih (fun y hy => hi y (List.mem_cons_of_mem x hy))]
    simp;omega

theorem cash_gen (h u k : Nat) : cash (gen h u k) = count k :=
  (cash_high (gen_high _ _ _)).trans (genlen _ _ _)

theorem discard (t x : Nat) (l r : List Nat) (h p : Nat) :
    exec ⟨t,l ++ x::r,h,p⟩ (pass (l.length+1)) = ⟨t,r,x,p+cash (h::l)⟩ := by
  induction l generalizing h p with
  | nil =>
    simp [exec,pass]
  | cons a l ih =>
    rw [List.cons_append,List.length_cons,pass,List.replicate_succ,exec,man]
    change exec ⟨t,l ++ x::r,a,p+gain h⟩ (pass (l.length+1)) = _
    rw [ih];simp only [cash_cons,Nat.add_assoc]

theorem discard_feed (x : Nat) (l r : List Nat) :
    exec (feed 0 (l ++ x::r)) (pass l.length) = ⟨0,r,x,cash l⟩ := by
  cases l with
  | nil => rfl
  | cons a l =>
    change exec ⟨0,l ++ x::r,a,0⟩ (pass (l.length+1)) = _
    rw [discard,Nat.zero_add]

theorem discard_mode (x : Nat) (l r : List Nat) :
    exec (feed 0 (l ++ x::r)) (skip l.length) = ⟨0,r,x,0⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [skip,List.length_cons,List.replicate_succ,exec]
    change exec (tick ⟨0,l ++ x::r,a,0⟩ (0+1)) (skip l.length) = _
    rw [mode,ite_self]
    exact ih

def promote (k x : Nat) : Script := 1 :: (skip (count k) ++ [x+1])

theorem promote_ok (k x t : Nat) (s : List Nat) :
    exec ⟨t,s,x,k+1⟩ (promote k x) = ⟨x,s,t,0⟩ := by
  rw [promote,exec,ax,cat,← genlen x 0 k,discard_mode]
  simp [exec]

theorem recover (x k : Nat) :
    ∃ w : Script, ∀ s, exec ⟨x,s,0,k+1⟩ w = ⟨x,s,0,0⟩ := by
  let l := gen 0 0 k ++ [E 0 0]
  obtain ⟨j,hj⟩ : ∃ j, cash l = j+1 := by
    have := count_pos k
    simp only [l,cash_append,cash_gen]
    exact ⟨count k + cash [E 0 0] - 1,by omega⟩
  refine ⟨1 :: (pass l.length ++ promote j x), ?_⟩
  intro s
  rw [exec,ax,cat]
  have e := discard_feed x l s
  unfold l at e
  rw [List.append_assoc,List.cons_append,List.nil_append] at e
  rw [e]
  change exec ⟨0,s,x,cash l⟩ _ = _
  rw [hj,promote_ok]

theorem finish (x p h : Nat) (l : List Nat) (pos : 0 < p + cash (h::l)) :
    ∃ w : Script, ∀ s, exec ⟨x,l ++ 0::s,h,p⟩ w = ⟨x,s,0,0⟩ := by
  obtain ⟨k,e⟩ : ∃ k, p + cash (h::l) = k+1 :=
    ⟨p + cash (h::l) - 1,by omega⟩
  obtain ⟨v,hv⟩ := recover x k
  exact ⟨pass (l.length+1) ++ v, fun s => by rw [cat,discard,e,hv]⟩

theorem two (k h : Nat) :
    ∃ l y z, gen h 0 k = l ++ [y,z] ∧ l.length=count k-2 ∧ 3 ≤ y ∧ 3 ≤ z := by
  let q := gen h 0 k
  let l := q.take (count k-2)
  have len : q.length = count k := genlen _ _ _
  have room := count_pos k
  have hl : l.length = count k - 2 := by simp [l,len]
  have eq : q=l ++ q.drop (count k-2) := (List.take_append_drop _ _).symm
  have hd : (q.drop (count k-2)).length = 2 := by rw [List.length_drop,len];omega
  obtain ⟨y,z,e⟩ : ∃ y z, q.drop (count k-2) = [y,z] := by
    generalize q.drop (count k-2) = r at hd ⊢
    rcases r with _|⟨y,_|⟨z,_|⟨a,r⟩⟩⟩ <;> simp at hd ⊢
  rw [e] at eq
  have hi : ∀ x ∈ q, 3 ≤ x := gen_high _ _ _
  refine ⟨l,y,z,eq,hl,hi y ?_,hi z ?_⟩ <;> rw [eq] <;> simp

def burst (k : Nat) : Script := 1 :: skip (count k-2)

theorem burst_ok (k h : Nat) :
    ∃ y z, 3 ≤ y ∧ 3 ≤ z ∧ ∀ t s,
      exec ⟨t,s,h,k+1⟩ (burst k) = ⟨0,z::E 0 h::t::s,y,0⟩ := by
  obtain ⟨l,y,z,e,len,hy,hz⟩ := two k h
  refine ⟨y,z,hy,hz,?_⟩
  intro t s
  rw [burst,exec,ax,e,←len,List.append_assoc]
  exact discard_mode y l _

#print axioms burst_ok
end RankField

