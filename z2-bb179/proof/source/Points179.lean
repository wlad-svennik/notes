import Pair179
namespace Second.Pres
open Ctx
noncomputable section
variable {m : Pres}

/-- An internal set of marks attached to a numerical shape. -/
structure Pt (m : Pres) where
 tag : m.N
 body : m.N → Prop
 real : ∃ X, ∀ i, body i ↔ m.mem i X
 null : tag = m.z → ∀ i, ¬body i

namespace Pt
variable {x y : Pt m}
theorem ext (t : x.tag=y.tag) (b : ∀ i,x.body i ↔ y.body i) : x=y := by
 cases x; cases y; cases t; cases funext (fun i => propext (b i)); rfl
theorem eq_iff (x y : Pt m) : x=y ↔ x.tag=y.tag ∧ ∀ i, x.body i ↔ y.body i :=
 ⟨by rintro rfl;exact ⟨rfl,fun _ => Iff.rfl⟩,fun h => ext h.1 h.2⟩
def pure (m : Pres) (n : m.N) : Pt m where
 tag := n
 body := fun _ => False
 real := by
   obtain ⟨X,e⟩ := m.ok.comprehension (.neg (.eq 0 0)) m.numbers m.sets
   exact ⟨X,fun i => by rw [e];simp [Structure.holds]⟩
 null := fun _ _ => id
abbrev zero (m : Pres) := pure m m.z
abbrev one (m : Pres) := pure m (m.s m.z)
def H (x : Pt m) := pure m x.tag
theorem tag0 {x : Pt m} (h : x.tag=m.z) : x=zero m :=
 ext h (fun i => ⟨x.null h i,False.elim⟩)
def pack (m : Pres) (n : m.N) (t : m.S) : Pt m where
 tag := n
 body := fun i => n ≠ m.z ∧ m.mem i t
 real := by
   by_cases e : n=m.z
   · simpa [e] using (show ∃ X, ∀ i, False ↔ m.mem i X from (zero m).real)
   · exact ⟨t,fun i => and_iff_right e⟩
 null := fun e _ h => h.1 e

theorem surj (x : Pt m) : ∃ a t, pack m a t = x := by
 obtain ⟨t,e⟩ := x.real
 refine ⟨x.tag,t,ext rfl (fun i => ⟨fun h => (e i).mpr h.2,fun h => ?_⟩)⟩
 exact ⟨fun a => x.null a i h,(e i).mp h⟩
end Pt

namespace Ctx
open Pt
structure Reg (c : Ctx m) (f : c.X → Pt m) : Prop where
 tag : Num c (fun x => (f x).tag)
 body : SetP c (fun x => (f x).body)
variable {c d : Ctx m} {f g : c.X → Pt m} {a : c.X → m.N}
theorem Reg.pre {u} (h : Reg c f) (w : Ext c d u) : Reg d (fun x => f (u x)) :=
 ⟨h.tag.pre w,h.body.pre w⟩
theorem Reg.up (h : Reg c f) : Reg c.up (fun x => f x.1) := h.pre c.drop
theorem Reg.upS (h : Reg c f) : Reg c.upS (fun x => f x.1) := h.pre c.dropS
theorem Reg.eq (h : Reg c f) (k : Reg c g) : Def c (fun x => f x = g x) := by
 simp only [Pt.eq_iff]
 apply Def.and (h.tag.eq k.tag)
 apply allN
 exact Def.iff h.body k.body
theorem pt (c : Ctx m) (y : Pt m) : Reg c (fun _ => y) := by
 obtain ⟨X,e⟩ := y.real
 obtain ⟨i,k⟩ := c.sc X
 refine ⟨c.fixed _,Def.congr (c.svar i) ?_⟩
 intro x
 change m.mem x.2 (c.s x.1 i) ↔ y.body x.2
 rw [k]
 exact (e _).symm
theorem Num.pure (h : Num c a) : Reg c (fun x => Pt.pure m (a x)) :=
 ⟨h,(c.pt (zero m)).body⟩
theorem exP {p : c.X → Pt m → Prop}
 (h : Def c.up.upS (fun x => p x.1.1 (pack m x.1.2 x.2))) :
 Def c (fun x => ∃ y, p x y) := by
 refine Def.congr (p:=fun x => ∃ n t,p x (pack m n t)) ?_ ?_
 · apply ex;apply exS;exact h
 · intro x
   exact ⟨fun ⟨_,_,h⟩ => ⟨_,h⟩,fun ⟨y,h⟩ => let ⟨_,_,e⟩ := surj y; ⟨_,_,e.symm ▸ h⟩⟩
theorem here (c : Ctx m) : Reg c.up.upS (fun x => pack m x.1.2 x.2) := by
 refine ⟨c.fresh.upS,?_⟩
 exact ((c.fresh.upS.up.eq (fixed _ _)).neg.and (c.up.upS.svar 0))
theorem Reg.more (h : Reg c f) : Reg c.up.upS (fun x => f x.1.1) := h.up.upS
theorem Num.more (h : Num c a) : Num c.up.upS (fun x => a x.1.1) := h.up.upS
end Ctx

def Good (f : Pt m → Pt m) := ∀ {c : Ctx m} {x}, Reg c x → Reg c (fun i => f (x i))
namespace Pt
def marks (x y : Pt m) (t : m.N) :=
 (∃ i,t=m.J m.z i ∧ x.body i) ∨ (∃ i,t=m.J (m.s m.z) i ∧ y.body i)
theorem marks_def {c : Ctx m} {x y : c.X → Pt m} (a : Reg c x) (b : Reg c y) :
    SetP c (fun v => marks (x v) (y v)) := by
 apply Def.or
 · apply ex
   exact ((fresh _).up.eq ((fixed _ _).pair (fresh _))).and a.body.up
 · apply ex
   exact ((fresh _).up.eq ((fixed _ _).pair (fresh _))).and b.body.up
def pair (x y : Pt m) : Pt m where
 tag := m.J x.tag y.tag
 body := marks x y
 real := realize (c:=base m) (p:=fun _ => marks x y) (marks_def ((base m).pt x) ((base m).pt y)) ()
 null := fun e => (m.ok.ne _ e).elim

theorem unpack (x y : Pt m) (i : m.N) :
    ((pair x y).body (m.J m.z i) ↔ x.body i) ∧
    ((pair x y).body (m.J (m.s m.z) i) ↔ y.body i) := by
 constructor
 · refine ⟨?_,fun h => .inl ⟨_,rfl,h⟩⟩
   rintro (⟨j,e,h⟩|⟨j,e,h⟩)
   · exact (m.inject e).2.symm ▸ h
   · exact (m.ok.ne _ (m.inject e).1.symm).elim
 · refine ⟨?_,fun h => .inr ⟨_,rfl,h⟩⟩
   rintro (⟨j,e,h⟩|⟨j,e,h⟩)
   · exact (m.ok.ne _ (m.inject e).1).elim
   · exact (m.inject e).2.symm ▸ h

theorem inj {x y a b : Pt m} (e : pair x y=pair a b) : x=a ∧ y=b := by
 obtain ⟨u,v⟩ := m.inject (show m.J x.tag y.tag=m.J a.tag b.tag from congrArg tag e)
 exact ⟨ext u (fun i => (unpack x y i).1.symm.trans (by rw [e]; exact (unpack a b i).1)),
        ext v (fun i => (unpack x y i).2.symm.trans (by rw [e]; exact (unpack a b i).2))⟩
theorem other (x y : Pt m) : (pair x y).tag ≠ m.s m.z := fun e => m.ok.ne _ (m.ok.inj _ _ e)
theorem hp (x y : Pt m) : H (pair x y) = pair (H x) (H y) := by
 refine ext ?_ ?_
 · rfl
 intro i
 change False ↔ marks (pure m _) (pure m _) i
 simp [marks,pure]
end Pt
theorem Ctx.Reg.pair {c : Ctx m} {x y} (a : Reg c x) (b : Reg c y) :
    Reg c (fun i => Pt.pair (x i) (y i)) := ⟨a.tag.pair b.tag,Pt.marks_def a b⟩
end
end Second.Pres
