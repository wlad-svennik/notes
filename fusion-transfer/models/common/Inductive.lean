import Comparable

namespace Internal
open World Classical
noncomputable section
variable {P : Type} [World P] [Slices P]
set_option maxHeartbeats 3000000

theorem leTrans {a b d : P} (u : Le a b) (v : Le b d) : Le a d := by
  obtain ⟨i,g,h⟩ := u
  obtain ⟨j,k,t⟩ := v
  let R (x y : P) := ∃ z, Edge a b i x z ∧ Edge b d j z y
  have m : Test (fun z => R (l z) (r z)) := by unfold R;edge_test
  obtain ⟨s,e⟩ := relations a d (R:=R) m
  refine ⟨s,?_,?_⟩
  · intro x y q r m n
    obtain ⟨z,p,r1⟩ := ((e _ _).mp m.2.2).2.2
    obtain ⟨w,q1,q2⟩ := ((e _ _).mp n.2.2).2.2
    exact (g _ _ _ _ p q1).trans (k _ _ _ _ r1 q2)
  · intro x hx
    obtain ⟨z,hz⟩ := h x hx
    obtain ⟨y,hy⟩ := t z hz.2.1
    exact ⟨y,hx,hy.2.1,(e _ _).mpr ⟨hx,hy.2.1,z,hz,hy⟩⟩

def Total (d x : P) := ∃ s, B d s ∧ B s x
omit [Slices P] in
theorem totalTest (d : P) : Test (Total d) :=
  tex (A:=fun x s => B d s ∧ B s x) (tand (tb (const _) projR) (tb projR projL))

/-- Under the contrary hypothesis every family of fibres B s indexed by
    s in B d has a greatest fibre up to represented injections. Decode
    the whole two-step range from one product, without Replacement. -/
theorem totalSmall (no : ¬ Nonempty (Seed P)) (d : P) : Small (Total d) := by
  let R (x y : P) := Le x y ∧ ¬ Le y x
  have tr : Test (fun z => R (l z) (r z)) :=
    tand tle (tnot (rel (R:=Le) tle projR projL))
  obtain ⟨m,_,mx⟩ := maximal no (A:=B d) (R:=R) (fun _ h => h) (tb (const _) input) tr
    ⟨_,p,rfl⟩ (fun _ h => h.2 h.1)
    (fun _ _ _ a b => ⟨leTrans a.1 b.1,fun r => a.2 (leTrans b.1 r)⟩)
  have inc (s) (hs : B d s) : Le s m := by
    rcases compareBounds no s m with l|r
    · exact l
    · exact Classical.byContradiction (fun n => mx s hs ⟨r,n⟩)
  obtain ⟨g,mg,ok⟩ := select (A:=fun s c => Emb s m c) (te projL (const m) projR)
  obtain ⟨f,mf,h⟩ := select (A:=fun z t => Edge (l z) m (g (l z)) t (r z))
    (tedge (ml projL) (const m) (comp mg (ml projL)) projR (mr projL))
  apply (image (product (bound d) (bound m)) mf).mono
  rintro x ⟨s,hs,hx⟩
  obtain ⟨matchg,full⟩ := ok s (inc s hs)
  obtain ⟨y,q⟩ := full x hx
  have w := h (pair s y) ⟨x,by rw [left,right];exact q⟩
  rw [left,right] at w
  exact ⟨pair s y,⟨s,hs,y,q.2.1,rfl⟩,(matchg _ _ _ _ q w).mpr rfl⟩

theorem seed : Nonempty (Seed P) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,h⟩ := fixed (tag (yes : P))
  have prepend (x) (hx : Total d x) (a) (ha : B (tag yes) a) : Total d (pair a x) := by
    obtain ⟨s,m,u,rfl⟩ := hx
    obtain ⟨v,i,j⟩ := move (h u) (show X d u (rd s u) from ⟨s,m,rfl⟩) ha
    exact ⟨v,i,_,j⟩
  obtain ⟨b,i,f,mi,mf,chart⟩ := chart (totalSmall no d)
  let Y (t : P) := B b t ∧ Total d (f t) ∧ t=i (f t)
  obtain ⟨a,e⟩ := encode (Y:=Y) (a:=b) (fun _ h => h.1)
    (tand (tb (const _) input) (tand (via (totalTest d) mf) (teq input (comp mi mf))))
  have entry (x) (hx : Total d x) : Sat a (i x) :=
    (e _).mpr ⟨(chart _ hx).1,by rw [(chart _ hx).2];exact ⟨hx,rfl⟩⟩
  let w := rd (rd d p) p
  have start := prepend w ⟨_,⟨p,rfl⟩,p,rfl⟩ _ (has_k _)
  have step (t) (ht : Sat a t) := prepend (f t) ((e _).mp ht).2.1 _ (has_x _)
  refine no ⟨⟨a,i (pair k w),_,comp mi (join (const yes) mf),entry _ start,
    fun _ ht => entry _ (step _ ht),.inl ⟨?_,?_⟩⟩⟩
  · intro x hx eq
    have u := congrArg f eq
    rw [(chart _ (step _ hx)).2,(chart _ start).2] at u
    exact distinct (inj u).1
  · intro x y hx hy eq
    have u := congrArg f eq
    rw [(chart _ (step _ hx)).2,(chart _ (step _ hy)).2] at u
    exact ((e _).mp hx).2.2.trans
      ((congrArg i (inj u).2).trans ((e _).mp hy).2.2.symm)
end
end Internal
#print axioms Internal.totalSmall
#print axioms Internal.seed
