import Common

namespace Internal
open World
noncomputable section
variable {P : Type} [World P]
def B (a x : P) := ∃ y, rd a y = x
def X (d t v : P) := ∃ s, B d s ∧ rd s t = v
def Store (d t a : P) := ∀ {g}, Map g → ∃ s, B d s ∧
  ∀ v, X d t v → rd s v = pair (rd a (g v)) v
class Slices (P : Type) [World P] : Prop where
  off : ∀ x y : P, x ≠ y → ∀ u v, D x y u = D x y v
  store : ∀ (x : P) {f}, Map f → ∃ d, ∀ t, Store d t (f (D x t (f t)))
end
end Internal

namespace FusionModel.Sep
open Internal Internal.World Classical
noncomputable section
variable (s : Sep)
local instance : World s.P := s.world
def nm (i : Nat) := s.π (Points.pt i)

theorem appN (i j) : s.nm (Points.ap i j) = s.lift i (s.nm j) :=
  congrArg s.π (Points.action i j).symm
theorem pairN {i} (hi : 0<i) (j) : s.nm (Points.pr i j) = s.pr (s.nm i) (s.nm j) :=
  congrArg s.π (Points.pairPoint hi j).symm
theorem idN (x) : s.lift Points.ident x = x := by
  obtain ⟨a,rfl⟩ := s.onto x
  exact congrArg s.π (Points.identAction a)
theorem prefixN {i} (hi : 0<i) (x) : s.lift (Points.Q i) x = s.pr (s.nm i) x := by
  obtain ⟨a,rfl⟩ := s.onto x
  exact congrArg s.π (Points.prefixAction hi a)
theorem rowN {c} (hc : 0<c) (b) (t : s.P) :
    let d := s.nm (Points.Q c)
    let v := rd (rd d t) (s.nm b)
    rd (rd d (s.nm (Points.Q (Points.ap c b)))) v =
      pair (rd (s.lift c (D (s.nm c) (s.nm b) (s.lift c (s.nm b)))) (s.lift b v)) v := by
  obtain ⟨a,rfl⟩ := s.onto t
  exact congrArg s.π (Points.storagePoint hc b a)

theorem off (x y : s.P) (n : x ≠ y) (u v : s.P) : D x y u = D x y v := by
  let R (a b : s.P) := ∀ f, s.Map f → D x y (f a) = D x y (f b)
  have eqv : Equivalence R :=
    ⟨fun _ _ _ => rfl,fun h _ m => (h _ m).symm,fun h j _ m => (h _ m).trans (j _ m)⟩
  have closed {f} (h : s.Map f) (a b : s.P) (e : R a b) : R (f a) (f b) :=
    fun _ m => e _ (s.mapComp m h)
  have bin (a b c d) (i : R a b) (j : R c d) : R (s.pr a c) (s.pr b d) :=
    eqv.trans (closed (s.mapPair (f:=fun t => t) (g:=fun _ => c) (input (P:=s.P)) (const c)) a b i) (closed (s.mapPair (f:=fun _ => b) (g:=fun t => t) (const b) (input (P:=s.P))) c d j)
  have base : R x y := by
    rintro f ⟨i,_,e⟩
    rw [← funext e]
    obtain ⟨a,rfl⟩ := s.onto x
    obtain ⟨b,rfl⟩ := s.onto y
    exact congrArg s.π (Points.compatibility i a b)
  exact s.simple R eqv (fun i => closed (s.mapLift i)) bin x y n base u v (fun t => t) (input (P:=s.P))

/-- Coherence at the identity would make both addresses constant
    even while the value returned at a slice can be changed. -/
theorem exception : ∃ i, 0<i ∧ s.nm i ≠ s.lift i (s.nm Points.ident) := by
  apply Classical.byContradiction
  intro bad
  let z := s.nm Points.ident
  have co (i) (h : 0<i) : s.nm i = s.lift i z := Classical.byContradiction fun e => bad ⟨i,h,e⟩
  let a := pair (p : s.P) yes
  obtain ⟨c,hc,fc⟩ := (show s.Map (fun _ => a) from const a)
  let d := s.nm (Points.Q c)
  let w := rd d (s.pr a z)
  have law (g) (mg : s.Map g) (y : s.P) :
      let v := rd (rd d y) (g z)
      rd w v = pair (rd a (g v)) v := by
    obtain ⟨b,hb,fb⟩ := mg
    have h := s.rowN hc b y
    dsimp only at h
    rw [co (Points.Q (Points.ap c b)) (Points.prpos _ _),
        s.prefixN (Points.apPos hc _), s.appN, co b hb, fc, fc, fb] at h
    simp only [fb] at h
    exact h
  have vary (x : s.P) : rd (rd d p) x = z := by
    apply Classical.byContradiction
    intro n
    let g (t u : s.P) := @ite _ (u=z) (Classical.propDecidable _) x t
    have h (t : s.P) := law (g t) (mif (teq input (const z)) (const x) (const t)) p
    have i := h p
    have j := h q
    simp only [g,ite_eq_left (Eq.refl z),ite_eq_right n] at i j
    have u := congrArg l (i.symm.trans j)
    rw [left,left] at u
    exact Internal.distinct ((diag p yes).symm.trans (u.trans (kill yes)))
  have h (x : s.P) := law (fun _ => x) (const x) p
  have i := h p
  have j := h q
  dsimp only at i j
  rw [vary] at i j
  have u := congrArg l (i.symm.trans j)
  rw [left,left] at u
  exact Internal.distinct ((diag p yes).symm.trans (u.trans (kill yes)))

theorem prescribe (x : s.P) {g} (mg : s.Map g) :
    ∃ i, 0<i ∧ s.nm i=x ∧ s.lift i=g := by
  obtain ⟨j,hj,ne⟩ := s.exception
  let n := Points.pr Points.ident j
  let e := s.nm n
  have point : e = pair (s.nm Points.ident) (s.nm j) := s.pairN Points.identPos _
  have line (t) : s.lift n t = pair t (s.lift j t) := by
    obtain ⟨a,rfl⟩ := s.onto t
    exact congrArg s.π ((Points.forkAction Points.identPos j a).trans
      (congrArg (fun z => Points.pair z (Points.act j a)) (Points.identAction a)))
  have miss (t) : s.lift n t ≠ e := by
    rw [line,point]
    intro h
    have u := congrArg l h
    have v := congrArg r h
    rw [left,left] at u
    rw [right,right,u] at v
    exact ne v.symm
  let f (t : s.P) := @ite _ (t=e) (Classical.propDecidable _) x (g (l t))
  have mf : s.Map f := mif (teq input (const e)) (const x) (comp mg projL)
  obtain ⟨a,_,h⟩ := mf
  refine ⟨Points.ap a n,Points.argPos _ (Points.prpos _ _),?_,?_⟩
  · rw [s.appN,h];exact ite_eq_left rfl
  · funext t
    have cp : s.lift (Points.ap a n) t = s.lift a (s.lift n t) := by
      obtain ⟨u,rfl⟩ := s.onto t
      exact congrArg s.π (Points.compAction a (Points.prpos _ _) u)
    rw [cp,h]
    unfold f
    rw [ite_eq_right (miss t),line,left]

theorem slices : Slices s.P where
  off := s.off
  store := by
    intro x f mf
    obtain ⟨c,hc,h1,h2⟩ := s.prescribe x mf
    refine ⟨s.nm (Points.Q c),?_⟩
    intro t g mg
    obtain ⟨b,_,h3,h4⟩ := s.prescribe t mg
    refine ⟨_,⟨s.nm (Points.Q (Points.ap c b)),rfl⟩,?_⟩
    rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    have h := s.rowN hc b y
    dsimp only at h
    rw [h1,h2,h3,h4] at h
    exact h
end
end FusionModel.Sep
#print axioms FusionModel.Sep.slices
