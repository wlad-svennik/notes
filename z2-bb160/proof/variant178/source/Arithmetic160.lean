import Universe160
namespace Z160.World
noncomputable section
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

/-- The small arguments are a coded image of the range of H. No
    idempotence or compatibility with pairing is assumed for H. -/
def pure (x : m.D) := ∃ t, m.H t = x
theorem pure0 : m.pure m.z := m.hz
def Packed (x y : m.D) := ∃ t, m.H t = x ∧ y = m.inj t
theorem choosePacked : ∃ g, m.Reg g ∧ ∀ x, (∃ y, m.Packed x y ∧ g x = m.H y) ∨
    (g x = m.z ∧ ¬∃ y, m.Packed x y) := by
  apply m.select
  unfold Packed
  refine m.ex ?_
  exact m.conj (m.equal (m.comp m.proj m.snd) (m.comp m.fst m.fst))
    (m.equal (m.comp m.snd m.fst) (m.comp m.shift m.snd))
def s := m.choosePacked.choose
theorem sD {f} (h : m.Reg f) : m.Reg (fun x => m.s (f x)) :=
  m.comp m.choosePacked.choose_spec.1 h

theorem s_eq {x} (h : m.pure x) : ∃ t, m.H t = x ∧ m.s x = m.H (m.inj t) := by
  rcases m.choosePacked.choose_spec.2 x with ⟨y,⟨t,e,rfl⟩,d⟩|⟨_,n⟩
  · exact ⟨t,e,d⟩
  · obtain ⟨t,e⟩ := h
    exact (n ⟨_,t,e,rfl⟩).elim

theorem s_inj_pure {x y} (hx : m.pure x) (hy : m.pure y) (e : m.s x = m.s y) : x = y := by
  obtain ⟨k,hk⟩ := m.store m.input ⟨m.pin,rfl⟩
  obtain ⟨a,rfl,ea⟩ := m.s_eq hx
  obtain ⟨b,rfl,eb⟩ := m.s_eq hy
  rw [ea,eb] at e
  exact (hk a).symm.trans ((congrArg (m.val k) e).trans (hk b))

def first := m.s m.z
def zero := m.s m.first
def sm (x) := ∃ a, m.pure a ∧ a ≠ m.z ∧ m.s a = x
theorem image {x} (h : m.pure x) : m.pure (m.s x) ∧ m.s x ≠ m.z := by
  obtain ⟨t,_,e⟩ := m.s_eq h
  exact ⟨⟨_,e.symm⟩,fun k => m.packed t (e.symm.trans k)⟩
theorem sm_pure {x} (h : m.sm x) : m.pure x := by
  obtain ⟨a,p,_,rfl⟩ := h
  exact (m.image p).1
theorem sm_ne {x} (h : m.sm x) : x ≠ m.z := by
  obtain ⟨a,p,_,rfl⟩ := h
  exact (m.image p).2
theorem small0 : m.sm m.zero := ⟨_,(m.image m.pure0).1,(m.image m.pure0).2,rfl⟩
theorem smallS {x} (h : m.sm x) : m.sm (m.s x) := ⟨_,m.sm_pure h,m.sm_ne h,rfl⟩
theorem s_inj {x y} (hx : m.sm x) (hy : m.sm y) (e : m.s x = m.s y) : x = y :=
  m.s_inj_pure (m.sm_pure hx) (m.sm_pure hy) e
theorem s_ne {x} (h : m.sm x) : m.s x ≠ m.zero := by
  intro e
  have eq := m.s_inj_pure (m.sm_pure h) (m.image m.pure0).1 e
  obtain ⟨a,p,ne,rfl⟩ := h
  exact ne (m.s_inj_pure p m.pure0 eq)

theorem smD {f} (h : m.Reg f) : m.Test (fun x => m.sm (f x)) := by
  unfold sm pure
  refine m.ex (m.conj (m.ex ?_) (m.conj (m.neg (m.equal m.snd (m.const _)))
    (m.equal (m.sD m.snd) (m.comp h m.fst))))
  exact m.equal (m.comp m.proj m.snd) (m.comp m.snd m.fst)

/-- The zero input is reserved to force the designated point into the
    range of each map stored by the coding row. -/
theorem storeSm {f} (h : m.Reg f) (hf : ∀ x, m.pure (f x)) :
    ∃ k, ∀ x, m.sm x → m.val k x = f x := by
  let P (x y : m.D) := (x = m.z → m.H y = m.pin) ∧ (x ≠ m.z → m.H y = f (m.s x))
  have test : m.Test (fun t => P (m.l t) (m.r t)) := by
    have q := m.equal m.fst (m.const m.z)
    have r := m.comp m.proj m.snd
    exact m.conj (m.imp q (m.equal r (m.const _)))
      (m.imp (m.neg q) (m.equal r (m.comp h (m.sD m.fst))))
  obtain ⟨g,d,eg⟩ := m.select (P:=P) test
  have p : g m.z = m.pin := by
    rcases eg m.z with ⟨y,w,e⟩|⟨_,n⟩
    · exact e.trans (w.1 rfl)
    · obtain ⟨y,q⟩ := m.pinPure
      exact (n ⟨y,fun _ => q,fun t => (t rfl).elim⟩).elim
  obtain ⟨k,e⟩ := m.store d ⟨_,p⟩
  refine ⟨k,?_⟩
  rintro _ ⟨a,u,ne,rfl⟩
  obtain ⟨t,c,w⟩ := m.s_eq u
  have b := (congrArg (m.val k) w).trans ((e t).trans (congrArg g c))
  rw [b]
  rcases eg a with ⟨y,v,eq⟩|⟨_,n⟩
  · exact eq.trans (v.2 ne)
  · obtain ⟨y,q⟩ := hf (m.s a)
    exact (n ⟨y,fun t => (ne t).elim,fun _ => q⟩).elim
def read (k x) := m.val k x = m.z
theorem mem {f g} (a : m.Reg f) (b : m.Reg g) : m.Test (fun x => m.read (f x) (g x)) :=
  m.equal (m.lookup a b) (m.const _)
theorem code {P} (h : m.Test P) : ∃ k, ∀ x, m.sm x → (m.read k x ↔ P x) := by
  obtain ⟨f,d,p,e⟩ := m.mark h
  obtain ⟨k,a⟩ := m.storeSm d p
  exact ⟨k,fun x p => by rw [read,a x p,e]⟩

def num (n) := m.sm n ∧ ∀ c, m.read c m.zero →
  (∀ t, m.sm t → m.read c t → m.read c (m.s t)) → m.read c n
theorem num0 : m.num m.zero := ⟨m.small0,fun _ h _ => h⟩
theorem numS {n} (e : m.num n) : m.num (m.s n) :=
  ⟨m.smallS e.1,fun c h k => k n e.1 (e.2 c h k)⟩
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
end
end Z160.World

namespace Z160.World
noncomputable section
variable (m : World)
set_option maxHeartbeats 1600000
/-- Update one small input to a prescribed small value. At all other
    small inputs, the output is unchanged whenever either value is numeric.
    This weaker statement permits a default of z outside the range of H. -/
theorem put (k : m.D) {p v} (hp : m.sm p) (hv : m.sm v) :
    ∃ j, m.val j p = v ∧ ∀ x, m.sm x → x ≠ p →
      (m.num (m.val j x) ∨ m.num (m.val k x)) → m.val j x = m.val k x := by
  let P (x y : m.D) := (x = p → m.H y = v) ∧ (x ≠ p → m.H y = m.val k x)
  have d : m.Test (fun t => P (m.l t) (m.r t)) := by
    have t := m.equal m.fst (m.const p)
    have q := m.comp m.proj m.snd
    exact m.conj (m.imp t (m.equal q (m.const _)))
      (m.imp (m.neg t) (m.equal q (m.lookup (m.const _) m.fst)))
  obtain ⟨g,a,e⟩ := m.select (P:=P) d
  have pureG (x) : m.pure (g x) := by
    rcases e x with ⟨y,_,w⟩|⟨w,_⟩
    · exact ⟨_,w.symm⟩
    · rw [w]
      exact m.pure0
  obtain ⟨j,r⟩ := m.storeSm a pureG
  refine ⟨j,?_,?_⟩
  · rw [r p hp]
    rcases e p with ⟨y,h,w⟩|⟨_,n⟩
    · exact w.trans (h.1 rfl)
    · obtain ⟨y,f⟩ := m.sm_pure hv
      exact (n ⟨y,fun _ => f,fun t => (t rfl).elim⟩).elim
  · intro x hx ne
    rw [r x hx]
    rcases e x with ⟨y,h,w⟩|⟨z,n⟩
    · exact fun _ => w.trans (h.2 ne)
    · rintro (h|h)
      · exact (m.sm_ne h.1 z).elim
      · obtain ⟨y,f⟩ := m.sm_pure h.1
        exact (n ⟨y,fun t => (ne t).elim,fun _ => f⟩).elim

/-- An iteration certificate is a partial table. An entry is present
    when its value is numeric, and each present entry must follow from its
    predecessor or be the seed. This avoids coding ordered pairs as small
    arguments. -/
def Trace (b : m.D) (F : m.D → m.D → Prop) (k : m.D) :=
  ∀ t, m.num t → m.num (m.val k t) →
    (t = m.zero ∧ m.val k t = b) ∨
    ∃ u, m.num u ∧ m.num (m.val k u) ∧ t = m.s u ∧ F (m.val k u) (m.val k t)

def iter (b : m.D) (F : m.D → m.D → Prop) (n y : m.D) :=
  ∃ k, m.Trace b F k ∧ m.val k n = y

theorem iter0 {b} (hb : m.num b) (F) : m.iter b F m.zero b := by
  obtain ⟨j,ej⟩ := m.storeSm (m.const m.z) (fun _ => m.pure0)
  obtain ⟨k,e,r⟩ := m.put j m.small0 hb.1
  refine ⟨k,?_,e⟩
  intro t nt nv
  by_cases h : t = m.zero
  · exact .inl ⟨h,h.symm ▸ e⟩
  · exact (m.sm_ne nv.1 ((r t nt.1 h (.inl nv)).trans (ej t nt.1))).elim

theorem iterS {b F n y z} (hn : m.num n) (hy : m.num y) (hz : m.num z)
    (h : m.iter b F n y) (e : F y z)
    (one : ∀ w, m.num w → F y w → w = z) : m.iter b F (m.s n) z := by
  obtain ⟨k,t,rfl⟩ := h
  have ns := m.numS hn
  by_cases v : m.num (m.val k (m.s n))
  · refine ⟨k,t,one _ v ?_⟩
    rcases t _ ns v with ⟨q,_⟩|⟨u,nu,_,q,f⟩
    · exact (m.s_ne hn.1 q).elim
    · obtain rfl := m.s_inj hn.1 nu.1 q
      exact f
  · obtain ⟨j,r,a⟩ := m.put k ns.1 hz.1
    refine ⟨j,?_,r⟩
    intro x nx nv
    by_cases q : x = m.s n
    · subst x
      have diff : n ≠ m.s n := by
        intro k'
        exact v (k' ▸ hy)
      rw [r]
      refine .inr ⟨n,hn,?_⟩
      rw [a n hn.1 diff (.inr hy)]
      exact ⟨hy,rfl,e⟩
    · have eq := a x nx.1 q (.inl nv)
      rw [eq] at nv ⊢
      rcases t x nx nv with g|⟨u,nu,nw,d,f⟩
      · exact .inl g
      · have ne : u ≠ m.s n := fun q' => v (q' ▸ nw)
        refine .inr ⟨u,nu,?_⟩
        rw [a u nu.1 ne (.inr nw)]
        exact ⟨nw,d,f⟩

def Def2 (P : m.D → m.D → Prop) := ∀ {f g}, m.Reg f → m.Reg g → m.Test (fun x => P (f x) (g x))
def Def3 (P : m.D → m.D → m.D → Prop) := ∀ {f g h}, m.Reg f → m.Reg g → m.Reg h →
  m.Test (fun x => P (f x) (g x) (h x))

theorem iterD {B F} (db : m.Reg B) (df : m.Def3 F) :
    m.Def3 (fun a => m.iter (B a) (F a)) := by
  intro f g h a n y
  unfold iter Trace
  refine m.ex (m.conj (m.all ?_) (m.equal (m.lookup m.snd (m.comp n m.fst)) (m.comp y m.fst)))
  have k := m.comp m.snd m.fst
  have v := m.lookup k m.snd
  have param := m.comp a (m.comp m.fst m.fst)
  refine m.imp (m.numD m.snd) (m.imp (m.numD v) (m.dis ?_ (m.ex ?_)))
  · exact m.conj (m.equal m.snd (m.const _)) (m.equal v (m.comp db param))
  · have w := m.lookup (m.comp k m.fst) m.snd
    exact m.conj (m.numD m.snd) (m.conj (m.numD w)
      (m.conj (m.equal (m.comp m.snd m.fst) (m.sD m.snd))
        (df (m.comp a (m.comp m.fst (m.comp m.fst m.fst))) w (m.comp v m.fst))))

theorem iterD' (b) {F} (hF : m.Def2 F) : m.Def2 (m.iter b F) :=
  fun a b' => m.iterD (F:=fun _ => F) (m.const b) (fun _ => hF) (m.const m.z) a b'

theorem inv {b F n y} (hn : m.num n) (hy : m.num y) (a : m.iter b F n y) :
    (n = m.zero ∧ y = b) ∨
    ∃ t u, m.num t ∧ m.num u ∧ n = m.s t ∧ m.iter b F t u ∧ F u y := by
  obtain ⟨k,t,rfl⟩ := a
  rcases t n hn hy with e|⟨u,nu,nw,d,f⟩
  · exact .inl e
  · exact .inr ⟨u,_,nu,nw,d,⟨k,t,rfl⟩,f⟩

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
  · refine ⟨b,hb,m.iter0 hb F,?_⟩
    intro z hz g
    rcases m.inv m.num0 hz g with h|⟨t,_,nt,_,e,_⟩
    · exact h.2
    · exact (m.s_ne nt.1 e.symm).elim
  · rintro t nt ⟨u,nu,hgu,uniq⟩
    obtain ⟨v,nv,f,one⟩ := ht u nu
    refine ⟨v,nv,m.iterS nt nu nv hgu f one,?_⟩
    intro z hz g
    rcases m.inv (m.numS nt) hz g with h|⟨a,y,na,ny,e,tg,k⟩
    · exact (m.s_ne nt.1 h.1).elim
    · obtain rfl := m.s_inj nt.1 na.1 e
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
end
end Z160.World
