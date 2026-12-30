import Points
namespace PointModel
open RawModel Gate42
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
variable (n : ¬ Generated 2)

theorem represented (a : Nat) : rep n (ev n a) := post n (identity n) a

theorem context : (model n).Context (rep n) where
  identity := identity n
  constant := constant n
  comp := fun _ _ h k => composition n h k
  left := fun v => pairRep n (identity n) (constant n v)
  right := pref n
  collapse := fun v w _ e => collapse n v w e
  simple := by
    intro q eqv actQ pairQ meet
    have critical : q (mk n vp) (mk n hp) := by
      apply Classical.byContradiction
      intro h
      let bigger : Good := {
        r := fun a b => q (mk n a) (mk n b)
        laws := {
          equiv := ⟨fun _ => eqv.refl _,fun e => eqv.symm e,fun e f => eqv.trans e f⟩
          map := fun a x y e => actQ _ (represented n a) (mk n x) (mk n y) e
          pairing := fun a b x y e f => pairQ (mk n a) (mk n b) (mk n x) (mk n y) e f }
        init := fun a b e => by rw [eqn n a b e]; exact eqv.refl _
        safe := h }
      have ext : grow (limit n) bigger := by
        intro a b e
        have h' : mk n a = mk n b := Quotient.sound e
        change q (mk n a) (mk n b)
        rw [h']; exact eqv.refl _
      obtain ⟨x,y,ne,hq⟩ := meet
      obtain ⟨a,rfl⟩ := reps n x
      obtain ⟨b,rfl⟩ := reps n y
      exact ne (Quotient.sound (maximal n bigger ext a b hq))
    have all (t : V n) : q (mk n vp) t := by
      have k := pairQ (mk n hp) (mk n hp) (mk n vp) (mk n hp) (eqv.refl _) critical
      have g := actQ _ (represented n 1) _ _ (pairQ _ _ t t k (eqv.refl _))
      change q (d n (R n (H n (mk n pt)) (mk n pt)) (H n (mk n pt)) t)
        (d n (H n (mk n pt)) (H n (mk n pt)) t) at g
      rw [lower, diagonal] at g
      exact g
    exact fun i j => eqv.trans (eqv.symm (all i)) (all j)

theorem off : (model n).off := (model n).payload (context n)
theorem dRep {f g h} (pf : rep n f) (pg : rep n g) (ph : rep n h) :
    rep n (fun t => d n (f t) (g t) (h t)) :=
  post n (pairRep n (pairRep n pg pf) ph) 1
theorem rRep {f g} (pf : rep n f) (pg : rep n g) :
    rep n (fun t => R n (f t) (g t)) :=
  post n (pairRep n pg pf) 0

theorem selector {f g i j} (pf : rep n f) (pg : rep n g) (pi : rep n i) (pj : rep n j)
    [dec : ∀ t, Decidable (f t = g t)] :
    rep n (fun t => if f t = g t then i t else j t) := by
  let x := mk n pt
  let p := R n (H n x) x
  let v := fun t => (model n).branch x (f t) (g t) (pr n p p)
  have pv : rep n v := dRep n (dRep n pf pg (constant n p))
    (dRep n pf pg (constant n (H n x))) (constant n (pr n p p))
  let u := v
  have pu : rep n u := pv
  have h := pairRep n pi pi
  have b := composition n (leftRep n) (post n (post n
    (pairRep n pu (pairRep n (pairRep n h h) (pairRep n pj pj))) 1) 1)
  change rep n (fun t => (model n).choose (u t) (i t) (j t)) at b
  obtain ⟨a,ha⟩ := b
  refine ⟨a,fun t => ?_⟩
  rw [ha]
  dsimp only
  by_cases he : f t = g t
  · rw [ite_eq_left he]
    have eu : u t = tag n (H n x) := by
      unfold u v
      rw [he,(model n).eq_branch]
      rfl
    rw [eu]
    exact (model n).choose_tag _ _ _ (tag_read n (H n x))
  · rw [ite_eq_right he]
    have eu : u t = pr n p p := by
      unfold u v
      rw [(model n).ne_branch (off n) _ _ _ _ he]
    rw [eu]
    exact (model n).choose_diag p (i t) (j t)

def best (b : Pos) (x : V n) := ev n b.val (pr n x (ev n (Q b.val) x))
theorem bestRep (b : Pos) : rep n (best n b) :=
  post n (pairRep n (identity n) (represented n (Q b.val))) b.val
theorem ordering (b : Pos) (x t : V n) :
    best n b x = d n (best n b x) (ev n b.val (pr n x t)) (ev n b.val (pr n x t)) := by
  obtain ⟨x,rfl⟩ := reps n x
  obtain ⟨a,rfl⟩ := reps n t
  let q := app b.val (pair x (app (Q b.val) x))
  let e := app b.val (pair x a)
  exact eqn n q (app 1 (pair (pair e q) e)) (lawC a.val b.val x.val x.property)
theorem minimum (b : Pos) (x : V n) :
    (∃ y, best n b x = ev n b.val (pr n x y)) ∧
    ∀ t, best n b x = d n (best n b x) (ev n b.val (pr n x t)) (ev n b.val (pr n x t)) :=
  ⟨⟨ev n (Q b.val) x,rfl⟩,ordering n b x⟩
end
#print axioms context
#print axioms off
#print axioms selector
#print axioms minimum
end PointModel
