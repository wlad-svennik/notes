import Complete179

/- Countable presentations permit a fixed list of free parameters. Every
   use of comprehension below is witnessed by an actual finitary Fm. -/
namespace Second
structure Pres extends Structure where
 ok : toStructure.Z2
 numbers : Nat → N
 sets : Nat → S
 ontoN : ∀ n, ∃ i, numbers i = n
 ontoS : ∀ Y, ∃ i, sets i = Y

theorem countable_of_con (h : ¬Refuted) : Nonempty Pres := by
 classical
 obtain ⟨_,g⟩ := compact h
 let dec (i : Nat) := if e : ∃ x, Encoding.name x=i then e.choose else Name.z
 have inv (x) : dec (Encoding.name x) = x := by
   unfold dec
   rw [dite_eq_left (show ∃ y, Encoding.name y=Encoding.name x from ⟨x,rfl⟩)]
   exact (Encoding.nameEq _ _).mp (Exists.choose_spec (show ∃ y, Encoding.name y=Encoding.name x from ⟨x,rfl⟩))
 refine ⟨⟨g.model,g.full,fun i => g.num (dec i),dec,?_,?_⟩⟩
 · intro x
   obtain ⟨a,rfl⟩ := Quotient.exists_rep x
   exact ⟨_,congrArg g.num (inv a)⟩
 · exact fun x => ⟨_,inv x⟩

def bump (u : Nat → Nat) : Nat → Nat
 | 0 => 0
 | i+1 => u i + 1
def Fm.ren (u v : Nat → Nat) : Fm → Fm
 | .eq i j => .eq (u i) (u j)
 | .zero i => .zero (u i)
 | .succ i j => .succ (u i) (u j)
 | .add i j k => .add (u i) (u j) (u k)
 | .mul i j k => .mul (u i) (u j) (u k)
 | .mem i j => .mem (u i) (v j)
 | .neg p => .neg (ren u v p)
 | .and p q => .and (ren u v p) (ren u v q)
 | .allN p => .allN (ren (bump u) v p)
 | .allS p => .allS (ren u (bump v) p)

theorem bump_ok {A : Type} {n n' : Nat → A} {u : Nat → Nat}
 (e : ∀ i, n i = n' (u i)) (a i) : push a n i = push a n' (bump u i) := by
 cases i with | zero => rfl | succ i => exact e i
theorem rename (m : Structure) (p : Fm) {u v n n' t t'}
 (e : ∀ i, n i = n' (u i)) (f : ∀ i, t i = t' (v i)) :
 m.holds p n t ↔ m.holds (p.ren u v) n' t' := by
 induction p generalizing u v n n' t t' with
 | neg p h => exact not_congr (h e f)
 | and p q h g => exact and_congr (h e f) (g e f)
 | allN p h => exact forall_congr' (fun a => h (bump_ok e a) f)
 | allS p h => exact forall_congr' (fun a => h e (bump_ok f a))
 | _ => simp only [Fm.ren,Structure.holds,e,f]

namespace Pres
variable {m : Pres}
structure Ctx (m : Pres) where
 X : Type
 n : X → Nat → m.N
 s : X → Nat → m.S
 nc : ∀ a, ∃ i, ∀ x, n x i = a
 sc : ∀ a, ∃ i, ∀ x, s x i = a
def base (m : Pres) : Ctx m where
 X := Unit
 n := fun _ => m.numbers
 s := fun _ => m.sets
 nc := fun a => let ⟨i,h⟩ := m.ontoN a; ⟨i,fun _ => h⟩
 sc := fun a => let ⟨i,h⟩ := m.ontoS a; ⟨i,fun _ => h⟩

namespace Ctx
variable {c d e : Ctx m}
def up (c : Ctx m) : Ctx m where
 X := c.X × m.N
 n := fun x => push x.2 (c.n x.1)
 s := fun x => c.s x.1
 nc := fun a => let ⟨i,h⟩ := c.nc a; ⟨i+1,fun x => h x.1⟩
 sc := fun a => let ⟨i,h⟩ := c.sc a; ⟨i,fun x => h x.1⟩
def upS (c : Ctx m) : Ctx m where
 X := c.X × m.S
 n := fun x => c.n x.1
 s := fun x => push x.2 (c.s x.1)
 nc := fun a => let ⟨i,h⟩ := c.nc a; ⟨i,fun x => h x.1⟩
 sc := fun a => let ⟨i,h⟩ := c.sc a; ⟨i+1,fun x => h x.1⟩
def Ext (c d : Ctx m) (u : d.X → c.X) : Prop :=
 ∃ i j : Nat → Nat, (∀ x k, c.n (u x) k = d.n x (i k)) ∧ (∀ x k, c.s (u x) k = d.s x (j k))
theorem drop (c : Ctx m) : Ext c c.up Prod.fst := ⟨Nat.succ,id,fun _ _ => rfl,fun _ _ => rfl⟩
theorem dropS (c : Ctx m) : Ext c c.upS Prod.fst := ⟨id,Nat.succ,fun _ _ => rfl,fun _ _ => rfl⟩
theorem Ext.lift {u} (h : Ext c d u) : Ext c.up d.up (fun x => (u x.1,x.2)) :=
 let ⟨i,j,a,b⟩ := h
 ⟨bump i,j,fun x => bump_ok (a x.1) x.2,fun x => b x.1⟩
def Def (c : Ctx m) (p : c.X → Prop) : Prop :=
 ∃ φ, ∀ x, p x ↔ m.holds φ (c.n x) (c.s x)
variable {p q : c.X → Prop}
theorem Def.pre {u} (h : Def c p) (w : Ext c d u) : Def d (fun x => p (u x)) :=
 let ⟨f,g⟩ := h
 let ⟨i,j,a,b⟩ := w
 ⟨f.ren i j,fun x => (g _).trans (rename _ f (a x) (b x))⟩
theorem Def.congr (h : Def c p) (k : ∀ x, p x ↔ q x) : Def c q :=
 let ⟨f,g⟩ := h
 ⟨f,fun x => (k x).symm.trans (g x)⟩
theorem Def.neg (h : Def c p) : Def c (fun x => ¬p x) :=
 let ⟨f,g⟩ := h
 ⟨.neg f,fun x => not_congr (g x)⟩
theorem Def.and (h : Def c p) (l : Def c q) : Def c (fun x => p x ∧ q x) :=
 let ⟨f,g⟩ := h
 let ⟨a,b⟩ := l
 ⟨.and f a,fun x => and_congr (g x) (b x)⟩
theorem Def.or (h : Def c p) (l : Def c q) : Def c (fun x => p x ∨ q x) :=
 (h.neg.and l.neg).neg.congr (fun _ => by grind)
theorem Def.imp (h : Def c p) (l : Def c q) : Def c (fun x => p x → q x) :=
 (h.and l.neg).neg.congr (fun _ => by grind)
theorem Def.iff (h : Def c p) (l : Def c q) : Def c (fun x => p x ↔ q x) :=
 ((h.imp l).and (l.imp h)).congr (fun _ => iff_def.symm)
theorem allN {p : c.X → m.N → Prop} (h : Def c.up (fun x => p x.1 x.2)) :
 Def c (fun x => ∀ y, p x y) :=
 let ⟨f,g⟩ := h
 ⟨.allN f,fun x => forall_congr' (fun y => g (x,y))⟩
theorem ex {p : c.X → m.N → Prop} (h : Def c.up (fun x => p x.1 x.2)) :
 Def c (fun x => ∃ y, p x y) :=
 (allN (c:=c) (p:=fun x y => ¬p x y) h.neg).neg.congr (fun _ => by simp)
theorem exS {p : c.X → m.S → Prop} (h : Def c.upS (fun x => p x.1 x.2)) :
 Def c (fun x => ∃ y, p x y) := by
 obtain ⟨f,g⟩ := h
 refine ⟨.neg (.allS (.neg f)),fun x => ?_⟩
 simp only [Structure.holds,Classical.not_forall,Classical.not_not]
 exact exists_congr fun y => g (x,y)
theorem realize {p : c.X → m.N → Prop} (h : Def c.up (fun x => p x.1 x.2)) (x) :
 ∃ X, ∀ y, p x y ↔ m.mem y X := by
 obtain ⟨φ,g⟩ := h
 obtain ⟨X,e⟩ := m.ok.comprehension φ (c.n x) (c.s x)
 exact ⟨X,fun y => (g (x,y)).trans (e y).symm⟩

def Num (c : Ctx m) (f : c.X → m.N) := Def c.up (fun x => x.2 = f x.1)
def SetP (c : Ctx m) (f : c.X → m.N → Prop) := Def c.up (fun x => f x.1 x.2)
variable {f g : c.X → m.N} {t : c.X → m.N → Prop}
theorem Num.pre {u} (h : Num c f) (w : Ext c d u) : Num d (fun x => f (u x)) := Def.pre h w.lift
theorem Num.up (h : Num c f) : Num c.up (fun x => f x.1) := h.pre c.drop
theorem Num.upS (h : Num c f) : Num c.upS (fun x => f x.1) := h.pre c.dropS
theorem SetP.pre {u} (h : SetP c t) (w : Ext c d u) : SetP d (fun x => t (u x)) := Def.pre h w.lift
theorem SetP.up (h : SetP c t) : SetP c.up (fun x => t x.1) := h.pre c.drop
theorem var (c : Ctx m) (i) : Num c (fun x => c.n x i) := ⟨.eq 0 (i+1),fun _ => Iff.rfl⟩
theorem fresh (c : Ctx m) : Num c.up Prod.snd := c.up.var 0
theorem svar (c : Ctx m) (i) : SetP c (fun x n => m.mem n (c.s x i)) := ⟨.mem 0 i,fun _ => Iff.rfl⟩
theorem fixed (c : Ctx m) (a) : Num c (fun _ => a) := by
 obtain ⟨i,h⟩ := c.nc a
 exact ⟨.eq 0 (i+1),fun x => (congrArg (fun b => x.2=b) (h x.1).symm).to_iff⟩
theorem useAt (c : Ctx m) (i) : Ext c.up c (fun x => (x,c.n x i)) :=
 ⟨push i id,id,by intro x k;cases k <;> rfl,fun _ _ => rfl⟩
theorem Num.atVar (h : Num c f) (i) : Def c (fun x => c.n x i = f x) := Def.pre h (c.useAt i)
theorem Num.sub (h : Num c f) {p : c.X → m.N → Prop}
 (k : Def c.up (fun x => p x.1 x.2)) : Def c (fun x => p x (f x)) :=
 (ex (c:=c) (p:=fun x a => a=f x ∧ p x a) (Def.and h k)).congr (fun _ => by simp)
theorem Num.eq (h : Num c f) (k : Num c g) : Def c (fun x => f x = g x) :=
 h.sub (p:=fun x a => a=g x) k
theorem SetP.mem (h : SetP c t) (k : Num c f) : Def c (fun x => t x (f x)) := k.sub (p:=t) h
theorem Num.succ (h : Num c f) : Num c (fun x => m.s (f x)) := by
 apply h.up.sub (p:=fun x a => x.2 = m.s a)
 exact ⟨.succ 0 1,fun _ => eq_comm⟩
theorem Num.add (h : Num c f) (k : Num c g) : Num c (fun x => m.add (f x) (g x)) := by
 apply h.up.sub (p:=fun x a => x.2 = m.add a (g x.1))
 apply k.up.up.sub (p:=fun x b => x.1.2 = m.add x.2 b)
 exact ⟨.add 1 0 2,fun _ => eq_comm⟩
theorem Num.mul (h : Num c f) (k : Num c g) : Num c (fun x => m.mul (f x) (g x)) := by
 apply h.up.sub (p:=fun x a => x.2 = m.mul a (g x.1))
 apply k.up.up.sub (p:=fun x b => x.1.2 = m.mul x.2 b)
 exact ⟨.mul 1 0 2,fun _ => eq_comm⟩
end Ctx
open Ctx
theorem inductionN {p : m.N → Prop} (h : SetP (base m) (fun _ => p))
 (b : p m.z) (s : ∀ i, p i → p (m.s i)) : ∀ i, p i := by
 obtain ⟨X,e⟩ := realize (p:=fun _ => p) (c:=base m) h ()
 exact fun i => (e i).mpr (m.ok.induction X ((e _).mp b)
   (fun a ha => (e _).mp (s a ((e _).mpr ha))) i)
end Pres
end Second
