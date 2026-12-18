import Reserve

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
open Classical FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open NFFn NFFn.NF188Finite
namespace CompactCount
open Swap
noncomputable section
variable {V : Type} [SetStructure V] [Nonempty V] [hT : V↓[ℒₛₑₜ] ⊧* 𝗡𝗙]
variable (a : Cascade.Algebra V) (ha : a.f = oldApp) (hk : a.k = oldK)
local infixl:70 " ⋆ " => a.f

def rich (a : Cascade.Algebra V) (u : V) :=
    (∀ t, u ≠ a.k t) ∧ (∀ t, u ≠ a.row t)

theorem hitOrMiss (hn : a.n = a.e) (x y : V) : a.row x ⋆ y = a.e ∨ a.row x ⋆ y = a.k a.e := by
  by_cases h : x=y
  · subst y
    exact Or.inl (a.special _).1
  · right
    apply a.ext
    intro t
    rw [a.ka,← hn]
    exact a.off _ _ h _

theorem twoOutputs (hn : a.n = a.e) (u x y : V) (ne : u ⋆ x ≠ u ⋆ y)
    (he : u ⋆ y ≠ a.e) (hd : u ⋆ y ≠ a.k a.e) : rich a u := by
  constructor
  · intro t h
    exact ne (by rw [h,a.ka,a.ka])
  · intro t h
    rw [h] at he hd
    exact (hitOrMiss a hn t y).elim he hd

theorem stable (N : Field V) (q : Start a) (p : V)
    (hp : ∀ x y, p ⋆ x = y ↔ Extend (Adj a N q) x x y)
    (x : V) (nr : ∀ t, x ≠ a.row t) (nq : x ≠ a.k q.val)
    (nk : ∀ t, x ≠ a.k (a.row t)) : p ⋆ x=x := by
  refine (hp _ _).mpr (Or.inr ⟨?_,rfl⟩)
  rintro ⟨y,h⟩
  rcases h with ⟨t,h,g⟩|⟨t,_,g⟩
  · rcases g with ⟨e,_⟩|⟨n,_,e,_⟩
    · exact nq (h.trans (congrArg a.k e))
    · exact nk n (h.trans (congrArg a.k e))
  · obtain ⟨n,e⟩ := jump_target a N q g
    exact nr n e

include ha hk in
theorem make (hn : a.n=a.e) (N : Field V) :
    ∃ (b : Cascade.Algebra V) (J F : V), b.f J J = J ∧ J ≠ F ∧
      (∀ x, b.f J (b.row x) = b.k x) ∧ b.f F F = b.gen ∧ b.f F J = b.gen ∧
      ∀ x, b.f (b.f F (b.f F x)) J = b.f F x := by
  let d := a.k a.e
  let r := a.k d
  have de : d ≠ a.e := a.diff _
  have re : r ≠ a.e := a.diff _
  have rd : r ≠ d := fun h => de (k_inj a h)
  obtain ⟨phi,phiIn,values⟩ := reserve d r rd.symm
  rw [← ha] at phiIn values
  let Q := a.b ⋆ a.b ⋆ a.k phi
  have proj (u x) : Q ⋆ u ⋆ x = u ⋆ (phi ⋆ x) := by
    unfold Q
    rw [a.ba,a.ka,a.ba,a.ka]
  have qk (u) : Q ⋆ a.k u = a.k u := by
    apply a.ext
    intro x
    rw [proj,a.ka,a.ka]
  have qd : Q ⋆ d = d := qk _
  have qr : Q ⋆ r = r := qk _
  have richQ : rich a Q :=
    twoOutputs a hn Q d r (by rw [qd,qr]; exact rd.symm) (by rw [qr]; exact re) (by rw [qr]; exact rd)
  have qe : Q ≠ a.e := by
    intro eq
    have g := proj a.e a.e
    rw [eq,a.identity,a.identity,a.identity] at g
    have g : a.e = phi ⋆ a.e ⋆ a.e := (a.identity _).symm.trans (congrArg (fun z => z ⋆ a.e) g)
    exact (values a.e a.e).elim (fun z => de (g.trans z).symm) (fun z => re (g.trans z).symm)
  let q : Start a := ⟨Q,fun x => (richQ.2 x).symm⟩
  obtain ⟨p,hp⟩ := getP a ha hk N q
  have ip (x) : p ⋆ (p ⋆ x) = x := by
    rcases (hp x _).mp rfl with h|⟨_,h⟩
    · exact (hp _ _).mpr (Or.inl h.symm)
    · rw [h]
      exact h
  have fix : p ⋆ a.e = a.e := (hp _ _).mpr (Or.inr ⟨fun ⟨y,h⟩ => adj_off a N q y h,rfl⟩)
  have same (u) (v : rich a u) : p ⋆ u = u := stable a N q p hp u v.2 (v.1 _) (fun t => v.1 _)
  have pq : p ⋆ Q = Q := same Q richQ
  have pd : p ⋆ d = d := stable a N q p hp d (fun t => (row_ne_k a t _).symm)
    (fun h => qe (k_inj a h).symm) (fun t h => row_ne_eye a t (k_inj a h).symm)
  have pr : p ⋆ r = r := stable a N q p hp r (fun t => (row_ne_k a t _).symm)
    (fun h => richQ.1 _ (k_inj a h).symm) (fun t h => row_ne_k a t _ (k_inj a h).symm)
  have noPhiRow (x t) : phi ⋆ x ≠ a.row t := by
    intro h
    have eq := (values x t)
    rw [h,(a.special _).1] at eq
    exact eq.elim de.symm re.symm
  have phiFixed (x) : p ⋆ (phi ⋆ x) = phi ⋆ x := by
    have k (u) (hu : phi ⋆ x = a.k u) : u = d ∨ u = r := by
      have temp := values x d
      rwa [hu,a.ka] at temp
    apply stable a N q p hp _ (noPhiRow x)
    · intro h
      exact (k _ h).elim (richQ.1 _) (richQ.1 _)
    · intro t h
      exact (k _ h).elim (row_ne_k a t _) (row_ne_k a t _)
  let b := KRelabel.algebra a p ip fix
  have kb (x) : b.k x = p ⋆ a.k x := rfl
  have kd : b.k b.e = d := pd
  have kr : b.k d = r := pr
  have row (x) : b.row x = p ⋆ a.row x := by
    apply b.ext
    intro y
    apply b.ext
    intro t
    have aux : b.f (p ⋆ a.row x) y = a.row x ⋆ y := by
      change p ⋆ (p ⋆ a.row x) ⋆ y = _
      rw [ip]
    rw [aux]
    have right : b.f (a.row x ⋆ y) t = a.row x ⋆ y ⋆ t := by
      change p ⋆ (a.row x ⋆ y) ⋆ t = _
      rcases hitOrMiss a hn x y with hz|hz
      · rw [hz,fix]
      · rw [hz,pd]
    rw [right]
    by_cases xy : x=y
    · subst y
      exact (b.diag x t).trans (a.diag x t).symm
    · exact (b.off x y xy t).trans (a.off x y xy t).symm
  have disj (t x) : p ⋆ a.row t ≠ phi ⋆ x := by
    intro h
    have z := congrArg (a.f p) h
    rw [ip,phiFixed] at z
    exact noPhiRow _ _ z.symm
  have gd : b.f b.gen d = b.e := by
    rw [← kd]
    apply b.ext
    intro t
    rw [b.identity]
    apply b.ext
    intro u
    rw [b.action,b.ka,b.identity]
  have gr : b.f b.gen r = r := by
    rw [← kr]
    apply b.ext
    intro t
    rw [b.ka]
    apply b.ext
    intro u
    rw [b.action,b.ka]
    rw [← kd,b.ka,b.ka]
  have ge : b.gen ≠ b.e := by
    intro eq
    rw [eq,b.identity] at gd
    exact de gd
  have gq : b.gen ≠ Q := by
    have h : b.f Q d = d := by change p ⋆ Q ⋆ d = d;rw [pq,qd]
    intro eq
    exact de (h.symm.trans ((congrArg (fun x => b.f x d) eq.symm).trans gd))
  have gnd : b.gen ≠ d := by
    intro eq
    rw [eq,← kd,b.ka] at gr
    exact re gr.symm
  have clean (u : V) (ne : b.f u d ≠ b.f u r)
      (outside : b.f u d ≠ b.e) (outd : b.f u d ≠ d) : rich a u := by
    have h : rich a (p ⋆ u) := twoOutputs a hn (p ⋆ u) r d ne.symm outside outd
    have eq := (ip u).symm.trans (same _ h)
    rw [eq]
    exact h
  have noGenRow (x) : b.gen ≠ a.row x := by
    intro h
    have e := (hp (a.row x) _).mp rfl
    rcases e with (⟨t,z,_⟩|⟨t,z,_⟩)|⟨_,z⟩
    · exact row_ne_k a x t z
    · change p ⋆ b.gen ⋆ d = b.e at gd
      change p ⋆ b.gen ⋆ r = r at gr
      rw [h,z,a.ka] at gd gr
      exact re (gr.symm.trans gd)
    · change p ⋆ b.gen ⋆ r = r at gr
      rw [h,z] at gr
      exact (hitOrMiss a hn x r).elim (fun v => re (gr.symm.trans v)) (fun v => rd (gr.symm.trans v))
  have det (x y z) : branch a p phi b.gen x y → branch a p phi b.gen x z → y=z := by
    rintro (⟨c,rfl,rfl⟩|⟨c,rfl,rfl⟩) (⟨t,v,rfl⟩|⟨t,v,rfl⟩)
    · have h := congrArg (a.f p) v
      rw [ip,ip] at h
      rw [row_inj a h]
    · exact (disj _ _ v).elim
    · exact (disj _ _ v.symm).elim
    · rw [phiIn v]
  obtain ⟨J,hJ⟩ := graphJ a ha hk p phi b.gen det
  have ex (x) : J ⋆ b.row x = b.k x := by
    rw [row,kb]
    exact (hJ _ _).mpr (Or.inl (Or.inl ⟨x,rfl,rfl⟩))
  have atD : J ⋆ b.row b.e = d := (ex _).trans kd
  have atR : J ⋆ b.row d = r := (ex _).trans kr
  have richJ : rich a J := twoOutputs a hn J (b.row b.e) (b.row d)
    (by rw [atD,atR]; exact rd.symm) (by rw [atR];exact re) (by rw [atR];exact rd)
  have pj := same _ richJ
  have notPhi (x) : J ≠ phi ⋆ x := by
    intro eq
    have v := values x (b.row r)
    rw [← eq,ex] at v
    rcases v with h|h
    · exact re (k_inj b (h.trans kd.symm))
    · exact rd (k_inj b (h.trans kr.symm))
  have self : b.f J J = J := by
    change p ⋆ J ⋆ J = J
    rw [pj]
    apply (hJ _ _).mpr
    refine Or.inr ⟨?_,rfl⟩
    rintro ⟨y,⟨c,e,_⟩|⟨x,e,_⟩⟩
    · have g := congrArg (a.f p) e
      rw [pj,ip] at g
      exact richJ.2 _ g
    · exact notPhi _ e
  have extJ (x) : b.f J (b.row x) = b.k x := by
    change p ⋆ J ⋆ b.row x = _
    rw [pj,ex]
  have qj : b.f Q J = b.gen := by
    change p ⋆ Q ⋆ J = _
    rw [pq]
    apply a.ext
    intro x
    rw [proj]
    exact (hJ _ _).mpr (Or.inl (Or.inr ⟨x,rfl,rfl⟩))
  have jd : J ⋆ d = d := by
    apply (hJ _ _).mpr
    refine Or.inr ⟨?_,rfl⟩
    rintro ⟨y,⟨c,e,_⟩|⟨x,e,_⟩⟩
    · have g := congrArg (a.f p) e
      rw [pd,ip] at g
      exact row_ne_k a _ _ g.symm
    · have v := values x d
      rw [← e,show d ⋆ d = a.e from a.ka _ _] at v
      exact v.elim de.symm re.symm
  have jg : J ≠ b.gen := by
    intro eq
    change p ⋆ b.gen ⋆ d = b.e at gd
    rw [← eq,pj,jd] at gd
    exact de gd
  have jq : J ≠ Q := by
    intro eq
    exact jg (self.symm.trans ((congrArg (fun u => b.f u J) eq).trans qj))
  obtain ⟨f,hf⟩ := getF a ha hk N q b.gen
  obtain ⟨l,atG,els⟩ := change_at f b.gen Q
  rw [← ha] at atG els
  let F := p ⋆ l
  have act (x) : b.f F x = l ⋆ x := by
    change p ⋆ (p ⋆ l) ⋆ x = _
    rw [ip]
  have fg : b.f F b.gen = Q := (act _).trans atG
  have deflt (x) (ng : x ≠ b.gen) (nq : x ≠ Q) (nr : ∀ n, x ≠ a.row n) : b.f F x = b.gen := by
    rw [act,els x ng]
    apply (hf _ _).mpr
    refine Or.inr ⟨?_,rfl⟩
    rintro ⟨y,⟨h,_⟩|⟨n,_,h,_⟩⟩
    · exact nq h
    · exact nr _ h
  have fj := deflt J jg jq richJ.2
  have fd := deflt d gnd.symm (richQ.1 _).symm (fun t => (row_ne_k a t _).symm)
  have fq : F ≠ Q := by
    intro e
    change p ⋆ F ⋆ d = b.gen at fd
    rw [e,pq,qd] at fd
    exact gnd fd.symm
  have nf : F ≠ b.gen := by
    intro e
    rw [e,gd] at fd
    exact ge fd.symm
  have rf : rich a (p ⋆ F) := twoOutputs a hn (p ⋆ F) b.gen d
    (show b.f F b.gen ≠ b.f F d by rw [fg,fd];exact gq.symm)
    (fun e => ge (fd.symm.trans e)) (fun e => gnd (fd.symm.trans e))
  have rF : rich a F := by
    have z := (ip F).symm.trans (same _ rf)
    rw [z]
    exact rf
  have ff := deflt F nf fq rF.2
  have jf : J ≠ F := by
    intro eq
    exact jg (self.symm.trans ((congrArg (fun u => b.f u J) eq).trans fj))
  refine ⟨b,J,F,self,jf,extJ,ff,fj,?_⟩
  have go (x y) (h : Jump a N q x y) : b.f F x = b.k x := by
    have ne : x ≠ b.gen := by
      rcases h with ⟨e,_⟩|⟨n,_,e,_⟩
      · exact fun t => gq (t.symm.trans e)
      · exact fun t => noGenRow n (t.symm.trans e)
    rw [act,els x ne,kb]
    exact ((hf x y).mpr (Or.inl h)).trans ((hp _ y).mpr (Or.inl (Or.inl ⟨x,rfl,h⟩))).symm
  intro x
  by_cases eq : x=b.gen
  · rw [eq,fg,go Q (a.row N.zero) (Or.inl ⟨rfl,rfl⟩),b.ka]
  have eq' : b.f F x = f ⋆ x := (act _).trans (els x eq)
  rw [eq']
  rcases (hf x _).mp rfl with h|⟨_,h⟩
  · have next : ∃ y, Jump a N q (f ⋆ x) y := by
      rcases h with ⟨_,z⟩|⟨n,hn',_,z⟩
      · exact ⟨_,Or.inr ⟨_,N.start,z,rfl⟩⟩
      · exact ⟨_,Or.inr ⟨_,N.step n hn',z,rfl⟩⟩
    obtain ⟨y,hy⟩ := next
    rw [go _ y hy,b.ka]
  · rw [h,fg,qj]
end
end CompactCount
#print axioms CompactCount.make
