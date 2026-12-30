import Core
/- Numerical names over the simple quotient. `key` is the storage key. Its
   point may depend on the action of at most one of the two names. -/
namespace Seven
open Core
noncomputable section
open Classical
variable {P : Type} [Core P]

structure Names (P : Type) [Core P] where
  pt : Nat → P
  F : Nat → P → P
  ap : Nat → Nat → Nat
  code : Nat → Nat → Nat
  Q : Nat → Nat
  key : Nat → Nat → Nat
  onto : ∀ x, ∃ n, 0 < n ∧ pt n = x
  maps : ∀ {f : P → P}, Map f → ∃ a, 0 < a ∧ F a = f
  named : ∀ a, 0 < a → Map (F a)
  appos : ∀ a b, 0 < b → 0 < ap a b
  codepos : ∀ a b, 0 < code a b
  Qpos : ∀ a, 0 < Q a
  keypos : ∀ a b, 0 < a → 0 < b → 0 < key a b
  appPt : ∀ a b, 0 < b → pt (ap a b) = F a (pt b)
  appF : ∀ a b, 0 < b → ∀ y, F (ap a b) y = F a (F b y)
  codePt : ∀ a b, 0 < a → 0 < b → pt (code a b) = cell (pt a) (pt b)
  codeF : ∀ a b, 0 < a → 0 < b → ∀ y, F (code a b) y = cell (F a y) (F b y)
  pre : ∀ a, 0 < a → ∀ y, F (Q a) y = cell y (pt a)
  keyPt : (∀ c b d, 0 < c → 0 < b → 0 < d → pt b = pt d → pt (key c b) = pt (key c d)) ∨
          (∀ c b d, 0 < c → 0 < b → 0 < d → pt c = pt d → pt (key c b) = pt (key d b))
  row : ∀ c b, 0 < c → 0 < b → ∀ y,
    let d := pt (Q c)
    let v := rd (rd d y) (pt b)
    rd (rd d (pt (Q (key c b)))) v = rd (F c v) (F b v)

variable (N : Names P)
theorem exception (i : Nat) : ∃ j, 0 < j ∧ N.pt j ≠ N.F j (N.pt i) := by
  apply Classical.byContradiction
  intro h
  let r := N.pt i
  have normal (j) (hj : 0 < j) : N.pt j = N.F j r :=
    Classical.byContradiction (fun hn => h ⟨j,hj,hn⟩)
  have qt (j) (hj : 0 < j) : N.pt (N.Q j) = cell r (N.pt j) :=
    (normal _ (N.Qpos _)).trans (N.pre _ hj r)
  have law (y : P) (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
      let v := rd (rd (cell r (N.F a r)) y) (N.F b r)
      rd (rd (cell r (N.F a r)) (cell r (N.pt (N.key a b)))) v = rd (N.F a v) (N.F b v) := by
    have step := N.row a b ha hb y
    dsimp only at step ⊢
    rw [qt a ha, qt _ (N.keypos _ _ ha hb), normal a ha, normal b hb] at step
    exact step
  have collapsed (x y t : P) : rd (rd (cell r x) y) t = r := by
    let v := rd (rd (cell r x) y) t
    apply Classical.byContradiction
    intro hn
    have hrv : r ≠ v := Ne.symm hn
    rcases N.keyPt with kp | kp
    · obtain ⟨u,hu⟩ := other (D p q p : P)
      obtain ⟨_,m,ea,fa⟩ := interp hrv x (cell p u)
      obtain ⟨a,ha,rfl⟩ := N.maps m
      obtain ⟨_,m,eb,fb⟩ := interp hrv t (p : P)
      obtain ⟨b,hb,rfl⟩ := N.maps m
      obtain ⟨_,m,ec,fc⟩ := interp hrv t (q : P)
      obtain ⟨c,hc,rfl⟩ := N.maps m
      have e := law y a b ha hb
      have f := law y a c ha hc
      dsimp only at e f
      rw [ea,eb] at e
      rw [ea,ec,← kp a b c ha hb hc (by rw [normal b hb,normal c hc,eb,ec])] at f
      have g := e.symm.trans f
      change rd (N.F a v) (N.F b v) = rd (N.F a v) (N.F c v) at g
      rw [fa,fb,fc,diag] at g
      exact hu (g.trans (off sep _ _))
    · obtain ⟨_,m,eb,_⟩ := interp hrv t t
      obtain ⟨b,hb,rfl⟩ := N.maps m
      obtain ⟨_,m,ea,fa⟩ := interp hrv x (cell (N.F b v) p)
      obtain ⟨a,ha,rfl⟩ := N.maps m
      obtain ⟨_,m,ec,fc⟩ := interp hrv x (cell (N.F b v) q)
      obtain ⟨c,hc,rfl⟩ := N.maps m
      have e := law y a b ha hb
      have f := law y c b hc hb
      dsimp only at e f
      rw [ea,eb] at e
      rw [ec,eb,← kp a b c ha hb hc (by rw [normal a ha,normal c hc,ea,ec])] at f
      have g := e.symm.trans f
      change rd (N.F a v) (N.F b v) = rd (N.F c v) (N.F b v) at g
      rw [fa,fc,diag,diag] at g
      exact sep g
  have trivialT (x t : P) : rd x t = r := by
    obtain ⟨w,hw⟩ := other r
    obtain ⟨_,m,ea,_⟩ := interp (Ne.symm hw) x x
    obtain ⟨a,ha,rfl⟩ := N.maps m
    obtain ⟨_,m,eb,_⟩ := interp (Ne.symm hw) t t
    obtain ⟨b,hb,rfl⟩ := N.maps m
    have e := law r a b ha hb
    dsimp only at e
    rw [collapsed,collapsed,ea,eb] at e
    exact e.symm
  exact sep (P:=P) ((diag (p:P) p).symm.trans ((trivialT _ _).trans ((trivialT _ _).symm.trans (diag (p:P) q))))

/-- Point and action of a name may be prescribed independently. -/
theorem prescribe (x : P) {g : P → P} (mg : Map g) :
    ∃ b, 0 < b ∧ N.pt b = x ∧ N.F b = g := by
  obtain ⟨i,hi,fi⟩ := N.maps (input (P:=P))
  obtain ⟨j,hj,ex⟩ := exception N i
  obtain ⟨e,s,t,n,me,inj,miss⟩ := inject (P:=P)
  have mc : Map (fun z : P => if z = N.pt j then t else s) :=
    edit (teq input (const _)) t (const s)
  obtain ⟨c,_,fc⟩ := N.maps mc
  obtain ⟨m,_,fm⟩ := N.maps me
  let A := N.ap c j
  let B := N.ap m i
  have hA : 0 < A := N.appos _ _ hj
  have hB : 0 < B := N.appos _ _ hi
  let k := N.code A B
  have hk : 0 < k := N.codepos _ _
  have pk : N.pt k = cell t (e (N.pt i)) := by
    rw [N.codePt _ _ hA hB,N.appPt _ _ hj,N.appPt _ _ hi,fc,fm]
    simp
  have fk (y : P) : N.F k y = cell (if N.F j y = N.pt j then t else s) (e y) := by
    rw [N.codeF _ _ hA hB,N.appF _ _ hj,N.appF _ _ hi,fc,fm,fi]
  -- a closed gate at the two keys never equals an injected value
  have clash (u v : P) : cell t (e u) ≠ cell s (e v) := by
    intro h
    have h' := congrArg (fun z => rd z t) h
    simp only [diag] at h'
    exact miss u (h'.trans (off n _ _))
  have inS {u v s' : P} (h : cell s' (e u) = cell s' (e v)) : u = v := by
    have h' := congrArg (fun z => rd z s') h
    simp only [diag] at h'
    exact inj _ _ h'
  have ik (y z : P) (h : N.F k y = N.F k z) : y = z := by
    rw [fk,fk] at h
    split at h <;> split at h
    · exact inS h
    · exact (clash _ _ h).elim
    · exact (clash _ _ h.symm).elim
    · exact inS h
  have out (y : P) : N.F k y ≠ N.pt k := by
    intro h
    rw [fk,pk] at h
    split at h
    next c => exact ex ((inS h) ▸ c).symm
    next c => exact clash _ _ h.symm
  obtain ⟨ρ,mρ,eρ⟩ := leftInv (N.named k hk) ik
  obtain ⟨a,_,fa⟩ := N.maps (edit (teq input (const (N.pt k))) x (comp mg mρ))
  refine ⟨N.ap a k,N.appos _ _ hk,?_,?_⟩
  · rw [N.appPt _ _ hk,fa]; simp
  · funext y
    rw [N.appF _ _ hk,fa]
    simp [out y,eρ]

theorem uniform (N : Names P) (f : P → P) (mf : Map f) : ∃ d, Stores f d := by
  obtain ⟨c,hc,_,fc⟩ := prescribe N p mf
  refine ⟨N.pt (N.Q c),?_⟩
  intro t g hg
  obtain ⟨b,hb,eb,fb⟩ := prescribe N t hg
  refine ⟨_,⟨N.pt (N.Q (N.key c b)),rfl⟩,?_⟩
  rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
  have e := N.row c b hc hb y
  dsimp only at e
  rw [eb,fc,fb] at e
  exact e
end
end Seven
#print axioms Seven.uniform
