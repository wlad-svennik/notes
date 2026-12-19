import Points155
namespace Second.Pres
open Ctx
noncomputable section
namespace Pt
variable {m : Pres}
def Unique (R : Pt m → Pt m → Prop) := ∀ {x y z}, R x y → R x z → y=z
def Visible (R : Pt m → Pt m → Prop) := ∀ {c : Ctx m} {x y}, Reg c x → Reg c y → Def c (fun i => R (x i) (y i))
open Classical in
def run (R : Pt m → Pt m → Prop) (x : Pt m) : Pt m :=
 if e : ∃ y,R x y then e.choose else zero m
variable {R : Pt m → Pt m → Prop}
theorem Unique.hit (h : Unique R) {x y} (e : R x y) : run R x = y := by
 have a : ∃ y,R x y := ⟨_,e⟩
 rw [run,dite_eq_left a]
 exact h a.choose_spec e
theorem miss {x} (h : ¬∃ y,R x y) : run R x = zero m := by rw [run,dite_eq_right h]
theorem Unique.graph (h : Unique R) (x y) :
    (R x y ∨ (¬∃ z,R x z) ∧ y=zero m) ↔ run R x = y := by
 constructor
 · exact fun e => e.elim (fun a => h.hit a) (fun ⟨n,e⟩ => (miss n).trans e.symm)
 · rintro rfl
   by_cases e : ∃ z,R x z
   · obtain ⟨z,k⟩ := e
     rw [h.hit k]; exact .inl k
   · exact .inr ⟨e,miss e⟩
theorem regular {f : Pt m → Pt m} (h : Visible (fun x y => f x=y)) : Good f := by
 intro c x a
 constructor
 · refine Def.congr (c:=c.up) (p:=fun i => ∃ y,f (x i.1)=y ∧ i.2=y.tag) ?_ ?_
   · apply exP
     exact (h a.up.more (here _)).and ((fresh _).more.eq (here _).tag)
   · intro i;simp
 · refine Def.congr (c:=c.up) (p:=fun i => ∃ y,f (x i.1)=y ∧ y.body i.2) ?_ ?_
   · apply exP
     exact (h a.up.more (here _)).and ((here _).body.mem (fresh _).more)
   · intro i;simp
theorem Unique.good (h : Unique R) (v : Visible R) : Good (run R) := by
 apply regular
 intro c x y a b
 refine Def.congr ?_ (fun i => h.graph (x i) (y i))
 apply Def.or (v a b)
 apply Def.and _ (b.eq (pt _ _))
 apply Def.neg
 apply exP
 exact v a.more (here _)

def Left (x y : Pt m) := ∃ z,x=pair y z
def Right (x y : Pt m) := ∃ z,x=pair z y
theorem lone : Unique (Left (m:=m)) :=
 fun ⟨_,h⟩ ⟨_,k⟩ => (inj (h.symm.trans k)).1
theorem rone : Unique (Right (m:=m)) :=
 fun ⟨_,h⟩ ⟨_,k⟩ => (inj (h.symm.trans k)).2
theorem lg : Good (run (Left (m:=m))) := by
 apply lone.good
 intro c x y a b
 apply exP
 exact a.more.eq (b.more.pair (here _))
theorem rg : Good (run (Right (m:=m))) := by
 apply rone.good
 intro c x y a b
 apply exP
 exact a.more.eq ((here _).pair b.more)

def addr (m : Pres) (i t j) := m.J i (m.J t j)
def Rep (k : Pt m) (i : m.N) (out : Pt m) :=
 ∀ j, (k.body (addr m i m.z j) ↔ out.tag=j) ∧ (k.body (addr m i (m.s m.z) j) ↔ out.body j)
theorem single {k : Pt m} {i x y} (a : Rep k i x) (b : Rep k i y) : x=y :=
 ext ((b _).1.mp ((a _).1.mpr rfl)).symm (fun j => (a j).2.symm.trans (b j).2)
theorem rep_def {c : Ctx m} {k i y} (a : Reg c k) (b : Num c i) (d : Reg c y) :
 Def c (fun v => Rep (k v) (i v) (y v)) := by
 apply allN
 exact ((a.body.up.mem (b.up.pair ((fixed _ _).pair (fresh _)))).iff (d.tag.up.eq (fresh _))).and
       ((a.body.up.mem (b.up.pair ((fixed _ _).pair (fresh _)))).iff (d.body.up.mem (fresh _)))

def Read (x y : Pt m) :=
 (∃ a,x=pair (pair a a) y) ∨
 (∃ k i,k.tag=m.s m.z ∧ x=pair k (pure m i) ∧ Rep k i y)
theorem read_def : Visible (Read (m:=m)) := by
 intro c x y a b
 apply Def.or
 · apply exP
   exact a.more.eq (((here _).pair (here _)).pair b.more)
 · apply exP
   apply ex
   exact ((here _).tag.up.eq (fixed _ _)).and
     ((a.more.up.eq ((here _).up.pair (fresh _).pure)).and (rep_def (here _).up (fresh _) b.more.up))

theorem read_one : Unique (Read (m:=m)) := by
 intro x y z u v
 rcases u with ⟨a,rfl⟩|⟨k,i,t,rfl,r⟩ <;> rcases v with ⟨b,e⟩|⟨l,j,s,e,q⟩
 · exact (inj e).2
 · exact (other a a ((congrArg tag (inj e).1).trans s)).elim
 · exact (other b b ((congrArg tag (inj e).1.symm).trans t)).elim
 · obtain ⟨rfl,h⟩ := inj e
   obtain rfl : i=j := congrArg tag h
   exact single r q
/-- Pure one in the first field selects projection. A diagonal has a
    paired first field. A graph code with tag one must carry a mark
    for every represented input, whereas pure one has no marks. -/
def Dispatch (x y : Pt m) := Read x y ∨ ∃ t, x = pair (one m) (pair y t)
theorem dispatch_def : Visible (Dispatch (m:=m)) := by
 intro c x y a b
 apply Def.or (read_def a b)
 apply exP
 exact a.more.eq ((pt _ _).pair (b.more.pair (here _)))
theorem disjoint {u v : Pt m} : ¬ Read (pair (one m) u) v := by
 rintro (⟨a,e⟩|⟨k,i,_,e,r⟩)
 · exact other a a (congrArg tag (inj e).1.symm)
 · have h : one m = k := (inj e).1
   subst k
   exact (r v.tag).1.mpr rfl
theorem dispatch_one : Unique (Dispatch (m:=m)) := by
 intro x y z a b
 rcases a with a|⟨u,rfl⟩ <;> rcases b with b|⟨v,e⟩
 · exact read_one a b
 · rw [e] at a
   exact (disjoint a).elim
 · exact (disjoint b).elim
 · exact (inj (inj e).2).1
def U (x : Pt m) := run Dispatch x
theorem project (x y : Pt m) : U (pair (one m) (pair x y)) = x :=
 dispatch_one.hit (.inr ⟨y,rfl⟩)
theorem diag (x y : Pt m) : U (pair (pair x x) y)=y := dispatch_one.hit (.inl (.inl ⟨x,rfl⟩))
theorem kill (x y t : Pt m) (e : x ≠ y) : U (pair (pair x y) t) = zero m := by
 apply miss
 rintro ⟨u,(⟨a,h⟩|⟨k,i,v,h,_⟩)|⟨b,h⟩⟩
 · have q := inj (inj h).1
   exact e (q.1.trans q.2.symm)
 · exact other x y ((congrArg tag (inj h).1).trans v)
 · exact other x y (congrArg tag (inj h).1)

/- A single comprehension collects the graph on all pure inputs.
   The two columns store the output shape and its complete set of marks. -/
def Bits (f : Pt m → Pt m) (t : m.N) :=
 ∃ i j, (t=addr m i m.z j ∧ (f (pure m i)).tag=j) ∨
         (t=addr m i (m.s m.z) j ∧ (f (pure m i)).body j)
theorem bits_def {f : Pt m → Pt m} (g : Good f) : SetP (base m) (fun _ => Bits f) := by
 apply ex
 apply ex
 have a := g (fresh (base m).up).pure
 apply Def.or
 · exact ((fresh _).up.up.eq ((fresh _).up.pair ((fixed _ _).pair (fresh _)))).and
     (a.tag.up.eq (fresh _))
 · exact ((fresh _).up.up.eq ((fresh _).up.pair ((fixed _ _).pair (fresh _)))).and
     (a.body.up.mem (fresh _))

theorem at_eq {i t j a b c} (e : addr m i t j = addr m a b c) :
    i=a ∧ t=b ∧ j=c := ⟨(m.inject e).1,m.inject (m.inject e).2⟩
theorem code {f : Pt m → Pt m} (g : Good f) : ∃ k, ∀ x : Pt m, U (pair k (H x))=f (H x) := by
 let k : Pt m := ⟨m.s m.z, Bits f, realize (c:=base m) (p:=fun _ => Bits f) (bits_def g) (),
    fun h => (m.ok.ne _ h).elim⟩
 refine ⟨k,fun x => dispatch_one.hit (.inl (.inr ⟨k,x.tag,rfl,rfl,?_⟩))⟩
 intro j
 constructor
 · refine ⟨?_,fun h => ⟨_,_,.inl ⟨rfl,h⟩⟩⟩
   rintro ⟨i,b,⟨e,h⟩|⟨e,h⟩⟩
   · obtain ⟨rfl,_,rfl⟩ := at_eq e
     exact h
   · exact (m.ok.ne _ (at_eq e).2.1.symm).elim
 · refine ⟨?_,fun h => ⟨_,_,.inr ⟨rfl,h⟩⟩⟩
   rintro ⟨i,b,⟨e,h⟩|⟨e,h⟩⟩
   · exact (m.ok.ne _ (at_eq e).2.1).elim
   · obtain ⟨rfl,_,rfl⟩ := at_eq e
     exact h
end Pt
end
end Second.Pres
