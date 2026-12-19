import Universe165
namespace Z165.World
variable (m : World)
set_option maxHeartbeats 1000000

theorem congr {P Q : m.D → Prop} (h : m.Test P) (k : ∀ t, P t ↔ Q t) : m.Test Q :=
  (funext fun t => propext (k t) : P = Q) ▸ h

theorem imp {A B} (h : m.Test A) (k : m.Test B) : m.Test (fun x => A x → B x) :=
  m.congr (m.neg (m.conj h (m.neg k))) (fun _ => by simp)
theorem dis {A B} (h : m.Test A) (k : m.Test B) : m.Test (fun x => A x ∨ B x) :=
  m.congr (m.neg (m.conj (m.neg h) (m.neg k))) (fun _ => by simp [Classical.or_iff_not_imp_left])
theorem ex {P : m.D → m.D → Prop} (h : m.Test (fun x => P (m.l x) (m.r x))) :
    m.Test (fun x => ∃ y, P x y) :=
  m.congr (m.neg (m.all (P:=fun x y => ¬ P x y) (m.neg h))) (fun _ => by simp)
theorem reindex {P : m.D → Prop} (h : m.Test P) {f} (a : m.Reg f) : m.Test (fun x => P (f x)) := by
  -- Supplied by the representation of tests in the quotient.
  exact m.substTest h a

def zero := m.pair m.z m.z
def s (x) := m.pair m.w x
theorem pair_inj {a b c d} (e : m.pair a b = m.pair c d) : a=c ∧ b=d := by
  have l := congrArg m.l e
  have r := congrArg m.r e
  rw [m.left,m.left] at l
  rw [m.right,m.right] at r
  exact ⟨l,r⟩
theorem s_inj {x y} (e : m.s x = m.s y) : x = y := (m.pair_inj e).2
theorem s_ne (x) : m.s x ≠ m.zero := fun e => m.nz (m.pair_inj e).1

def sm (x) := m.H x = x
theorem small0 : m.sm m.zero := by simp [sm,zero,m.hp,m.hz]
theorem smallS {x} (h : m.sm x) : m.sm (m.s x) := by
  unfold sm at *
  rw [s,m.hp,m.hw,h]
theorem smallP {x y} (h : m.sm x) (k : m.sm y) : m.sm (m.pair x y) := by
  unfold sm at *
  rw [m.hp,h,k]
def num (n) := m.sm n ∧ ∀ c, m.read c m.zero →
  (∀ t, m.sm t → m.read c t → m.read c (m.s t)) → m.read c n
theorem num0 : m.num m.zero := ⟨m.small0,fun _ h _ => h⟩
theorem numS {n} (e : m.num n) : m.num (m.s n) :=
  ⟨m.smallS e.1,fun c h k => k n e.1 (e.2 c h k)⟩
theorem smD {f} (h : m.Reg f) : m.Test (fun x => m.sm (f x)) := m.equal (m.comp m.proj h) h
theorem sD {f} (h : m.Reg f) : m.Reg (fun x => m.s (f x)) := m.fork (m.const _) h
theorem numD {f} (h : m.Reg f) : m.Test (fun x => m.num (f x)) := by
  unfold num
  refine m.conj (m.smD h) (m.all ?_)
  refine m.imp (m.mem m.snd (m.const _)) (m.imp (m.all ?_) (m.mem m.snd (m.comp h m.fst)))
  exact m.imp (m.smD m.snd) (m.imp (m.mem (m.comp m.snd m.fst) m.snd)
    (m.mem (m.comp m.snd m.fst) (m.sD m.snd)))

theorem ind {P} (d : m.Test P) (base : P m.zero)
    (step : ∀ x, m.num x → P x → P (m.s x)) {x} (hx : m.num x) : P x := by
  obtain ⟨c,ec⟩ := m.code (m.conj (m.numD m.input) d)
  suffices h : m.read c x from ((ec x hx.1).mp h).2
  apply hx.2 c ((ec m.zero m.small0).mpr ⟨m.num0,base⟩)
  intro y hy h
  obtain ⟨n,p⟩ := (ec y hy).mp h
  exact (ec _ (m.smallS hy)).mpr ⟨m.numS n,step y n p⟩
end Z165.World

namespace Z165.World
variable (m : World)
set_option maxHeartbeats 1600000
/-- Least coded graph with a given seed and step relation. -/
def iter (b : m.D) (F : m.D → m.D → Prop) (n y : m.D) :=
  ∀ c, m.read c (m.pair m.zero b) →
    (∀ t, ∀ u, ∀ v, m.num t → m.num u → m.num v →
      m.read c (m.pair t u) → F u v → m.read c (m.pair (m.s t) v)) →
    m.read c (m.pair n y)
theorem iter0 (b F) : m.iter b F m.zero b := fun _ a _ => a
theorem iterS {b F n y z} (hn : m.num n) (hy : m.num y) (hz : m.num z)
    (h : m.iter b F n y) (e : F y z) : m.iter b F (m.s n) z :=
  fun c a k => k n y z hn hy hz (h c a k) e

def Def2 (P : m.D → m.D → Prop) := ∀ {f g}, m.Reg f → m.Reg g → m.Test (fun x => P (f x) (g x))
def Def3 (P : m.D → m.D → m.D → Prop) := ∀ {f g h}, m.Reg f → m.Reg g → m.Reg h →
  m.Test (fun x => P (f x) (g x) (h x))

theorem iterD {B F} (db : m.Reg B) (df : m.Def3 F) :
    m.Def3 (fun a => m.iter (B a) (F a)) := by
  intro f g h a n y
  unfold iter
  refine m.all ?_
  refine m.imp (m.mem m.snd (m.fork (m.const _) (m.comp db (m.comp a m.fst)))) ?_
  refine m.imp (m.all ?_) (m.mem m.snd (m.fork (m.comp n m.fst) (m.comp y m.fst)))
  refine m.all ?_
  refine m.all ?_
  have l2 := m.comp m.fst m.fst
  have l3 := m.comp m.fst l2
  have t := m.comp m.snd l2
  have u := m.comp m.snd m.fst
  have c := m.comp m.snd l3
  exact m.imp (m.numD t) (m.imp (m.numD u) (m.imp (m.numD m.snd)
    (m.imp (m.mem c (m.fork t u)) (m.imp (df (m.comp a (m.comp m.fst l3)) u m.snd)
      (m.mem c (m.fork (m.sD t) m.snd))))))

theorem iterD' (b) {F} (hF : m.Def2 F) : m.Def2 (m.iter b F) :=
  fun a b' => m.iterD (F:=fun _ => F) (m.const b) (fun _ => hF) (m.const m.z) a b'

theorem inv {b F n y} (hb : m.sm b) (d : m.Def2 F) (hn : m.num n) (hy : m.num y) (a : m.iter b F n y) :
    (n = m.zero ∧ y = b) ∨
    ∃ t u, m.num t ∧ m.num u ∧ n = m.s t ∧ m.iter b F t u ∧ F u y := by
  let P (x : m.D) := m.iter b F (m.l x) (m.r x) ∧
    ((m.l x = m.zero ∧ m.r x = b) ∨
      ∃ t u, m.num t ∧ m.num u ∧ m.l x = m.s t ∧ m.iter b F t u ∧ F u (m.r x))
  have di : m.Def2 (m.iter b F) := m.iterD' b d
  have dp : m.Test P := by
    unfold P
    refine m.conj (di m.fst m.snd) (m.dis (m.conj (m.equal m.fst (m.const _))
      (m.equal m.snd (m.const _))) (m.ex ?_))
    refine m.ex ?_
    have t := m.comp m.snd m.fst
    have e := m.comp m.fst m.fst
    exact m.conj (m.numD t) (m.conj (m.numD m.snd)
      (m.conj (m.equal (m.comp m.fst e) (m.sD t))
      (m.conj (di t m.snd) (d m.snd (m.comp m.snd e)))))
  obtain ⟨c,ec⟩ := m.code dp
  
  · have seed : m.read c (m.pair m.zero b) := by
      apply (ec _ (m.smallP m.small0 hb)).mpr
      simp only [P,m.left,m.right]
      exact ⟨m.iter0 b F,.inl ⟨True.intro,True.intro⟩⟩
    have hold := (ec _ (m.smallP hn.1 hy.1)).mp (a c seed (by
      intro t u v nt nu nv h f
      have r := (ec _ (m.smallP nt.1 nu.1)).mp h
      apply (ec _ (m.smallP (m.numS nt).1 nv.1)).mpr
      simp only [P,m.left,m.right] at r ⊢
      exact ⟨m.iterS nt nu nv r.1 f,.inr ⟨t,u,nt,nu,rfl,r.1,f⟩⟩))
    simp only [P,m.left,m.right] at hold
    exact hold.2
def total (F : m.D → m.D → Prop) :=
  ∀ x, m.num x → ∃ y, m.num y ∧ F x y ∧ ∀ z, m.num z → F x z → z = y

theorem iterate {b F} (hb : m.num b) (d : m.Def2 F) (ht : m.total F) :
    m.total (m.iter b F) := by
  let G := m.iter b F
  have dg : m.Def2 G := m.iterD' b d
  let P (n : m.D) := ∃ y, m.num y ∧ G n y ∧ ∀ z, m.num z → G n z → z = y
  have dp : m.Test P := by
    unfold P
    refine m.ex ?_
    refine m.conj (m.numD m.snd) (m.conj (dg m.fst m.snd) (m.all ?_))
    exact m.imp (m.numD m.snd) (m.imp (dg (m.comp m.fst m.fst) m.snd)
      (m.equal m.snd (m.comp m.snd m.fst)))
  intro n hn
  apply m.ind dp _ _ hn
  · refine ⟨b,hb,m.iter0 b F,?_⟩
    intro z hz g
    rcases m.inv hb.1 d m.num0 hz g with h|⟨t,_,_,_,e,_⟩
    · exact h.2
    · exact (m.s_ne _ e.symm).elim
  · rintro t nt ⟨u,nu,hgu,uniq⟩
    obtain ⟨v,nv,f,one⟩ := ht u nu
    refine ⟨v,nv,m.iterS nt nu nv hgu f,?_⟩
    intro z hz g
    rcases m.inv hb.1 d (m.numS nt) hz g with h|⟨a,y,_,ny,e,tg,k⟩
    · exact (m.s_ne t h.1).elim
    · obtain rfl := m.s_inj e
      obtain rfl := uniq y ny tg
      exact one _ hz k

def add (x) := m.iter x (fun a b => m.s a = b)
def mul (x) := m.iter m.zero (fun a b => m.add a x b)
theorem addD : m.Def3 m.add := m.iterD (F:=fun _ a b => m.s a = b) m.input (fun _ a b => m.equal (m.sD a) b)
theorem mulD : m.Def3 m.mul := m.iterD (F:=fun x a b => m.add a x b) (m.const m.zero) (fun a b c => m.addD b a c)
theorem plus {x} (hx : m.num x) : m.total (m.add x) :=
  m.iterate hx (fun a b => m.equal (m.sD a) b)
    (fun _ n => ⟨_,m.numS n,rfl,fun _ _ e => e.symm⟩)
theorem times {x} (hx : m.num x) : m.total (m.mul x) :=
  m.iterate m.num0 (fun a b => m.addD a (m.const x) b)
    (fun _ n => m.plus n _ hx)
#print axioms times
end Z165.World
