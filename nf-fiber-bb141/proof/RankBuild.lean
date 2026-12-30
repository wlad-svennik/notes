import RankPad
namespace RankField
open CountUp (E)
open Ranked133 (M gen feed)
open Shared (chunk kept)
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

/-- One spare stack slot is consumed. Other stack entries are preserved. -/
def Built (x : Nat) := ∃ w : Script, ∀ h s, 3 ≤ h →
    exec ⟨0,0::s,h,0⟩ w = ⟨x,s,0,0⟩

theorem Built.zero : Built 0 := by
  refine ⟨0::promote 0 0,?_⟩
  intro h s hi
  rw [exec,man,gain_high hi]
  exact promote_ok 0 0 _ _

/-- The first row is already in cache, so a later row can be reached by
at least one MAN. Its positive rank makes promotion available. -/
theorem Built.emit {x : Nat} (k d : Nat) (hx : x ∈ (gen 0 d k).tail) : Built x := by
  obtain ⟨l,r,e,hl⟩ : ∃ l r, gen 0 d k = l ++ x::r ∧ l ≠ [] := by
    cases eq : gen 0 d k with
    | nil => simp [eq] at hx
    | cons a s =>
      rw [eq,List.tail_cons] at hx
      obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
      exact ⟨a::l,r,rfl,by simp⟩
  have hi : ∀ y ∈ l, 3 ≤ y := by
    intro y hy
    apply gen_high 0 d k
    rw [e]; exact List.mem_append_left _ hy
  obtain ⟨j,hj⟩ : ∃ j, cash l = j+1 := by
    rw [cash_high hi]
    have : 0 < l.length := by cases l <;> simp_all
    exact ⟨l.length-1,by omega⟩
  obtain ⟨u,y,v,hy,hv,a⟩ := init_slots 1
  obtain ⟨w,b⟩ := argument k
  let f := r ++ 1 :: 0 :: (v ++ [1])
  have pos : 0 < 0+cash (0::f) := by
    simp only [f,cash_cons,cash_append,hv.value];omega
  obtain ⟨q,hq⟩ := finish x 0 0 f pos
  refine ⟨u ++ w ++ (d+1) :: (pass l.length ++ promote j x ++ q),?_⟩
  intro h s hh
  rw [cat,cat,a _ _ hh,b _ _ hy,exec,ax,e,List.append_assoc,List.cons_append,cat,cat,discard_feed,hj,promote_ok]
  have c := hq s
  unfold f at c
  rw [List.append_assoc,List.cons_append,List.cons_append,List.append_assoc,List.cons_append,List.nil_append] at c
  exact c

theorem tail_append {α : Type} (l r : List α) (h : l ≠ []) :
    (l ++ r).tail = l.tail ++ r := by
  cases l with
  | nil => contradiction
  | cons => rfl

theorem gen_ne (h d k : Nat) : gen h d k ≠ [] := by
  intro e
  have a := genlen h d k
  rw [e,List.length_nil] at a
  have := count_pos k
  omega

theorem select {x a u} (h r : Nat)
    (e : x ∈ if a=0 then (chunk a u (h+r+1)).tail else kept a u (h+r+1)) :
    x ∈ (gen h u (a+r)).tail := by
  induction r generalizing h with
  | zero =>
    cases a with
    | zero => exact e
    | succ a =>
      rw [Nat.add_zero,gen,tail_append _ _ (gen_ne _ _ _)]
      exact List.mem_append_right _ e
  | succ r ih =>
    rw [Nat.add_succ,gen,tail_append _ _ (gen_ne _ _ _)]
    apply List.mem_append_left
    apply ih
    rwa [show h+1+r+1 = h+(r+1)+1 by omega]

theorem Built.row (a b c x : Nat) (hc : 0<c)
    (hx : x ∈ if a=0 then (chunk a b c).tail else kept a b c) : Built x := by
  obtain ⟨r,rfl⟩ : ∃ r, c = r+1 := ⟨c-1,by omega⟩
  exact Built.emit (a+r) b (select 0 r (by rwa [Nat.zero_add]))

theorem Built.inner (a b c x : Nat) (hc : 0<c)
    (hx : x ∈ (chunk a b c).tail) : Built x := by
  apply Built.row a b c _ hc
  split
  · exact hx
  · rename_i h
    rw [kept,ite_eq_right h]
    exact List.mem_cons_of_mem _ (List.mem_of_mem_tail hx)

theorem Built.det {a b : Nat} (f : Built (E a b)) (g : Built a) : Built b := by
  obtain ⟨vf,hf⟩ := f
  obtain ⟨vg,hg⟩ := g
  obtain ⟨u,y,v,hy,hv,hu⟩ := init_slots 2
  cases hv with
  | @cons j _ v hj hv =>
    cases hv with
    | @cons i _ v hi hv =>
      cases hv
      obtain ⟨w,z,q,hz,hq,hw⟩ := slots 1
      cases hq with
      | @cons r _ q hr hq =>
        cases hq
        obtain ⟨m,hm⟩ : ∃ m, 0 + cash (0::[r,0,1]) = m+1 := by
          simp only [cash_cons,gain_high hr,cash_nil]
          exact ⟨gain 0 + gain 0 + gain 1,by omega⟩
        obtain ⟨c,hc⟩ := finish b 0 i [0,1] (by simp only [cash_cons,gain_high hi];omega)
        refine ⟨u ++ vg ++ [0,0] ++ w ++ vf ++ pass 4 ++ promote m a ++ [b+1] ++ c,?_⟩
        intro h s hh
        rw [cat,cat,cat,cat,cat,cat,cat,cat,hu _ _ hh,hg _ _ hy]
        simp only [List.cons_append,List.nil_append,exec,man,List.tail_cons,List.headD_cons,
          gain_high hj,show gain 0=0 from rfl,Nat.zero_add]
        rw [hw,hf _ _ hz]
        have d := discard (E a b) a [r,0,1] (i::0::1::0::s) 0 0
        rw [hm] at d
        simp only [List.cons_append,List.nil_append] at d ⊢
        change exec (exec (exec (exec _ (pass [r,0,1].length.succ)) (promote m a)) [b+1]) c = _
        rw [d,promote_ok]
        simpa only [exec,mode,ite_true,List.tail_cons,List.headD_cons,List.cons_append,List.nil_append] using hc s

def raise : Script := 0 :: burst 0

theorem raise_ok (x t h : Nat) (l : List Nat) (hi : 3 ≤ h) :
    ∃ y z, 3 ≤ y ∧ 3 ≤ z ∧
      exec ⟨t,x::l,h,0⟩ raise = ⟨0,z::E 0 x::t::l,y,0⟩ := by
  obtain ⟨y,z,hy,hz,e⟩ := burst_ok 0 x
  refine ⟨y,z,hy,hz,?_⟩
  rw [raise,exec,man,gain_high hi]
  exact e _ _

theorem detects (p : Built 2) :
    ∃ w : Script, ∀ m : M, 3 ≤ m.h → m.p=0 → m.s≠[] → Hit m w := by
  obtain ⟨v,hv⟩ := p
  let u := raise ++ raise ++ raise ++ [1,1] ++ v ++ [0,0] ++ promote 0 0
  refine ⟨u ++ [0],?_⟩
  rintro ⟨t,s,h,p⟩ hi ep ne
  change 3 ≤ h at hi
  change p=0 at ep
  subst p
  cases s with
  | nil => exact False.elim (ne rfl)
  | cons x s =>
    obtain ⟨a,b,ha,hb,e⟩ := raise_ok x t h s hi
    obtain ⟨c,d,hc,hd,f⟩ := raise_ok b 0 a (E 0 x::t::s) ha
    obtain ⟨j,k,hj,hk,g⟩ := raise_ok d 0 c (E 0 b::0::E 0 x::t::s) hc
    refine ⟨u,[],rfl,?_⟩
    unfold u
    rw [cat,cat,cat,cat,cat,cat,e,f,g]
    simp only [exec,mode,ite_self,List.tail_cons,List.headD_cons]
    rw [hv _ _ (header hd)]
    simp only [man,List.tail_cons,List.headD_cons,gain_high (header hb),
      show gain 0=0 from rfl,Nat.zero_add]
    exact congrArg M.h (promote_ok 0 0 2 _)

#print axioms Built.det
#print axioms Built.row
#print axioms detects
end RankField

