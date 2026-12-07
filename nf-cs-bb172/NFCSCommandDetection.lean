import NFCSCommandWords

namespace NFCS.Commands
open Literal

def Variant.Proved : Variant → Nat → Prop
  | .stock => Positive.Deriv
  | .ranked => Derivable ten

theorem Variant.zero (v : Variant) : v.Proved 0 := by
  cases v with
  | stock => exact .row ⟨0,0,0,0,Nat.le_refl _,header,List.mem_cons_self ..,Or.inl (by decide),rfl⟩
  | ranked => exact .row ⟨0,0,0,0,Nat.le_refl _,header,List.mem_cons_self ..,rfl⟩

theorem Variant.detach (v : Variant) {a b : Nat} : v.Proved (I a b) → v.Proved a → v.Proved b := by
  cases v with
  | stock => exact Positive.Deriv.mp
  | ranked => exact Derivable.mp

theorem builds_mp (v : Variant) (a b : Nat) {major minor : List Command}
    (m : Builds v a minor) (M : Builds v (I a b) major) :
    Builds v b (reset v ++ minor ++ major ++ [mode 0,mode 1,mp b]) := by
  intro t ts k
  unfold Builds at m M
  simp only [Variant.run_append,reset_spec,m,M]
  simp [Variant.run,Variant.step,mode,mp,nip]

private theorem nine_builds {e : Expr} (he : e∈ten) (u a b c : Nat) (le : u≤a) :
    ∃ w, Builds .ranked (e.value u a b c) w := by
  rcases ten_mem_nine_or_zero he with hn | rfl
  · exact builds_row .ranked u a b c le e hn (Or.inl rfl)
  · exact builds_row .ranked 0 0 0 0 (Nat.le_refl _) header (List.mem_cons_self ..) (Or.inl rfl)

theorem builds (v : Variant) {n : Nat} (d : v.Proved n) : ∃ w, Builds v n w := by
  cases v with
  | stock =>
    induction d with
    | row hh =>
      obtain ⟨u,a,b,c,le,e,he,allowed,rfl⟩ := hh
      exact builds_row .stock u a b c le e he (Or.inr allowed)
    | @mp a b _ _ major minor =>
      obtain ⟨M,hM⟩ := major
      obtain ⟨m,hm⟩ := minor
      exact ⟨_,builds_mp .stock a b hm hM⟩
  | ranked =>
    induction d with
    | row hh =>
      obtain ⟨u,a,b,c,le,e,he,rfl⟩ := hh
      exact nine_builds he u a b c le
    | @mp a b _ _ major minor =>
      obtain ⟨M,hM⟩ := major
      obtain ⟨m,hm⟩ := minor
      exact ⟨_,builds_mp .ranked a b hm hM⟩

def Sound (v : Variant) (s : State) : Prop :=
  v.Proved s.top ∧ (∀ x∈s.stack,v.Proved x) ∧ v.Proved s.cache

private theorem nip_sound (v : Variant) (s : State) (hs : Sound v s) : Sound v (nip s) := by
  refine ⟨hs.1,fun x hx => hs.2.1 x (List.mem_of_mem_tail hx),?_⟩
  change v.Proved (s.stack.headD 0)
  generalize e : s.stack = ts
  cases ts with
  | nil => exact v.zero
  | cons x xs => exact hs.2.1 x (e ▸ List.mem_cons_self ..)

private theorem value_sound (v : Variant) (h u q : Nat) (ds : Nat → Nat) (i : Nat)
    (e : Expr) (he : e∈v.rows) (safe : e≠separator ∨ i<v.last h q) :
    v.Proved (v.atValue h u q ds i e) := by
  cases v with
  | ranked =>
    exact NumericalCompleteness.arbitrary_instance e (nine_mem_ten he) _ _ _ _
  | stock =>
    apply Positive.Deriv.row
    let p := Variant.stock.param h u ds i
    have le : p ≤ Variant.stock.param h u ds (i+1) := Nat.le_add_right _ _
    refine ⟨p,_,_,_,le,e,he,?_,rfl⟩
    rcases safe with ne | interior
    · exact Or.inl ne
    · apply Or.inr
      change 0<h-i
      have b := Nat.lt_of_lt_of_le interior (Nat.min_le_left h q)
      omega

private theorem saved_sound (v : Variant) (h u q : Nat) (ds : Nat→Nat) (x : Nat)
    (hx : x∈v.saved h u q ds) : v.Proved x := by
  rcases List.mem_append.mp hx with fin | hist
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp fin)
    apply value_sound
    · rw [Variant.rows_eq]; exact List.mem_append_left _ he
    · left
      intro eq; subst e
      cases v <;> revert he <;> decide
  · obtain ⟨i,hi,occ⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hist)
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp occ
    exact value_sound v h u q ds i e he (Or.inr (List.mem_range.mp hi))

theorem step_sound (v : Variant) (c : Command) (s : State) (hs : Sound v s) : Sound v (v.step c s) := by
  unfold Variant.step
  dsimp only
  split
  · split
    · exact nip_sound v s hs
    · exact ⟨hs.2.2,hs.2.1,hs.1⟩
  · apply nip_sound
    refine ⟨?_,hs.2.1,v.zero⟩
    split
    · rename_i eq
      exact v.detach (eq ▸ hs.2.2) hs.1
    · exact v.zero
  · rename_i q
    refine ⟨v.zero,?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with saved | tail
      · exact saved_sound v _ _ _ _ _ saved
      · rcases List.mem_cons.mp tail with rfl | tail
        · exact hs.1
        · exact hs.2.1 x tail
    · apply value_sound
      · rw [Variant.rows_eq]; apply List.mem_append_right; simp
      · exact Or.inl (by decide)

theorem run_sound (v : Variant) (w : List Command) (s : State) (h : Sound v s) : Sound v (v.run w s) := by
  induction w generalizing s with
  | nil => exact h
  | cons c cs ih => exact ih _ (step_sound v c s h)

def Detects (v : Variant) (w : List Command) (s : State) : Prop :=
  ∃ pre c post, w=pre++c::post ∧ observes c (v.run pre s)

theorem detecting_word (v : Variant) (h : v.Proved 3) :
    ∃ w, ∀ t ts k p, Detects v w ⟨t,ts,k,p,0⟩ := by
  obtain ⟨w,hw⟩ := builds v h
  unfold Builds at hw
  let pre := reset v ++ w ++ [mode 1]
  refine ⟨pre++[mode 1],fun t ts k p => ⟨pre,mode 1,[],rfl,?_⟩⟩
  simp only [pre,Variant.run_append,reset_spec,hw]
  exact ⟨rfl,rfl⟩

theorem sound_detection (v : Variant) (w : List Command) (s : State) (hs : Sound v s)
    (h : Detects v w s) : v.Proved 3 := by
  obtain ⟨pre,c,post,_,_,obs⟩ := h
  exact obs ▸ (run_sound v pre s hs).2.2

theorem detection_iff_ground (v : Variant) :
    (∃ w, Detects v w ⟨0,[],0,0,0⟩) ↔ v.Proved 3 := by
  constructor
  · rintro ⟨w,h⟩
    exact sound_detection v w _ ⟨v.zero,by simp,v.zero⟩ h
  · intro h
    obtain ⟨w,hw⟩ := detecting_word v h
    exact ⟨w,hw 0 [] 0 0⟩

#print axioms detecting_word
#print axioms detection_iff_ground
end NFCS.Commands
