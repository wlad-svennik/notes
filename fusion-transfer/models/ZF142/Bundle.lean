import Bisim
namespace Internal
open World
noncomputable section
open Classical
variable {P : Type} [World P]
variable [Slices P]
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000


def node (d i u : P) := sh d (pair i u)
omit [Slices P] in
theorem node_inj {d i j u v : P} (e : node d i u = node d j v) : i=j ∧ u=v :=
  inj (inj e).1
omit [Slices P] in
theorem mnode (d : P) {f g : P → P} (a : Map f) (b : Map g) :
    Map (fun x => node d (f x) (g x)) := join (join a b) (const _)

theorem bundle {X : P → Prop} (s : Small X) (t : Test X) (g : ∀ i, X i → Good i) :
    ∃ w, Good w ∧ ∀ y, Bel y w ↔ ∃ i, X i ∧ EqG y i := by
  obtain ⟨d,h⟩ := shift (P:=P)
  have nk (i u) : node d i u ≠ k := h _
  let A (i v : P) := ∃ u, Fld (l i) u ∧ v=node d i u
  let Y (v : P) := v=k ∨ ∃ i, X i ∧ A i v
  let R (a b : P) := (a=k ∧ ∃ i, X i ∧ b=node d i (r i)) ∨
    ∃ i u v, a=node d i u ∧ b=node d i v ∧ Child (l i) u v
  have ma : Test (fun z => A (l z) (r z)) := by
    unfold A node sh; graph_test
  have sy : Small Y := (singleton k).union (selector (A:=A) t ma s fun i _ =>
    image (smallFld (l i)) (mnode d (const _) input))
  have my : Test Y := by
    apply tor (teq input (const _))
    apply tex
    exact tand (via t projR) (rel (R:=A) ma projR projL)
  have mr' : Test (fun z => R (l z) (r z)) := by
    unfold R node sh
    apply tor
    · apply tand (teq projL (const _))
      apply tex
      apply tand (via t projR)
      graph_test
    · graph_test
  have yr (i) (hi : X i) (u) (hu : Fld (l i) u) : Y (node d i u) :=
    .inr ⟨i,hi,u,hu,rfl⟩
  have rc (i u b) : R (node d i u) b ↔ ∃ v, Child (l i) u v ∧ b=node d i v := by
    constructor
    · rintro (⟨e,_⟩|⟨j,w,v,e,f,c⟩)
      · exact (nk _ _ e).elim
      · obtain ⟨rfl,rfl⟩ := node_inj e
        exact ⟨_,c,f⟩
    · rintro ⟨v,c,e⟩
      exact .inr ⟨i,u,v,rfl,e,c⟩
  have root (b) : R k b ↔ ∃ i, X i ∧ b=node d i (r i) := by
    constructor
    · rintro (⟨_,v⟩|⟨i,u,_,e,_⟩)
      · exact v
      · exact (nk i u e.symm).elim
    · exact fun v => .inl ⟨rfl,v⟩
  have wf (U) (m : Test U) : Minimal Y R U := by
    rintro ⟨a,e,f⟩
    by_cases occ : ∃ i, X i ∧ ∃ u, Fld (l i) u ∧ U (node d i u)
    · obtain ⟨i,hi,v,hv,uv⟩ := occ
      obtain ⟨u,hu,uu,min⟩ := (g i hi).1.min (via m (mnode d (const i) input)) ⟨v,hv,uv⟩
      refine ⟨_,yr i hi u hu,uu,?_⟩
      intro b _ ab
      obtain ⟨w,c,rfl⟩ := (rc i u b).mp ab
      exact min w c.1 c
    · have no (i) (hi : X i) (v) (hv : Fld (l i) v) (t : U (node d i v)) : False :=
        occ ⟨i,hi,v,hv,t⟩
      rcases e with rfl|⟨i,hi,u,hu,rfl⟩
      · refine ⟨k,.inl rfl,f,?_⟩
        intro b _ ab
        obtain ⟨i,hi,rfl⟩ := (root b).mp ab
        exact no i hi _ (g i hi).2
      · exact (no i hi u hu f).elim
  obtain ⟨D,wd,fd,cd⟩ := graph (R:=R) sy my mr' wf
  have embed (i) (hi : X i) : EqG (pair D (node d i (r i))) i := by
    let T (a b : P) := ∃ u, Fld (l i) u ∧ a=pair D (node d i u) ∧
      (b=pair (l i) u ∨ (b=i ∧ u=r i))
    have m : Test (fun z => T (l z) (r z)) := by unfold T node sh;graph_test
    apply coind (R:=T) m _ ⟨r i,(g i hi).2,rfl,.inr ⟨rfl,rfl⟩⟩
    rintro a b ⟨u,hu,rfl,bh⟩
    have kb (v) : Kid b v ↔ ∃ w, Child (l i) u w ∧ v=pair (l i) w := by
      rcases bh with rfl|⟨rfl,rfl⟩
      · exact kid_pair
      · rfl
    have ci (v) := cd _ v (yr _ hi u hu)
    constructor
    · intro x kx
      obtain ⟨v,c,rfl⟩ := kid_pair.mp kx
      obtain ⟨w,z,rfl⟩ := (rc i u v).mp ((ci v).mp c).2
      exact ⟨_,(kb _).mpr ⟨w,z,rfl⟩,w,z.1,rfl,.inl rfl⟩
    · intro x kx
      obtain ⟨w,z,rfl⟩ := (kb x).mp kx
      have c := (ci _).mpr ⟨yr i hi _ z.1,(rc _ _ _).mpr ⟨w,z,rfl⟩⟩
      exact ⟨_,kid_pair.mpr ⟨_,c,rfl⟩,w,z.1,rfl,.inl rfl⟩
  have yk : Y k := .inl rfl
  refine ⟨pair D k,good_pair.mpr ⟨wd,(fd _).mpr yk⟩,?_⟩
  intro y
  constructor
  · rintro ⟨v,kv,e⟩
    obtain ⟨u,c,rfl⟩ := kid_pair.mp kv
    obtain ⟨i,hi,rfl⟩ := (root u).mp ((cd _ _ yk).mp c).2
    exact ⟨_,hi,e.trans (embed i hi)⟩
  · rintro ⟨i,hi,e⟩
    have c := (cd _ _ yk).mpr ⟨yr i hi _ (g i hi).2,(root _).mpr ⟨i,hi,rfl⟩⟩
    exact ⟨_,kid_pair.mpr ⟨_,c,rfl⟩,e.trans (embed i hi).symm⟩
#print axioms bundle

end
end Internal
