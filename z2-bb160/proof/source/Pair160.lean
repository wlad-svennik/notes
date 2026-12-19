import Define160

/- Elementary arithmetic in a possibly nonstandard number sort. -/
namespace Second.Pres
open Ctx
variable (m : Pres)
local infixl:65 " +ₘ " => m.add
local infixl:70 " *ₘ " => m.mul
local notation "S" => m.s
local notation "Z" => m.z

theorem pred (a) : a=Z ∨ ∃ b, a=S b := by
 apply inductionN (m:=m) (p:=fun a => a=Z ∨ ∃ b, a=S b) _ (.inl rfl) (fun i _ => .inr ⟨i,rfl⟩) a
 apply Def.or ((fresh _).eq (fixed _ _))
 apply ex
 exact (fresh _).up.eq (fresh _).succ

theorem zeroAdd (a) : Z +ₘ a = a := by
 apply inductionN (m:=m) (p:=fun a => Z +ₘ a = a) _ (m.ok.add0 _) _ a
 rotate_left
 · intro i h; rw [m.ok.addS,h]
 · exact ((fixed _ _).add (fresh _)).eq (fresh _)
theorem succAdd (a b) : S a +ₘ b = S (a +ₘ b) := by
 apply inductionN (m:=m) (p:=fun b => S a +ₘ b = S (a +ₘ b)) _ _ _ b
 rotate_left
 · rw [m.ok.add0,m.ok.add0]
 · intro i h; rw [m.ok.addS,m.ok.addS,h]
 · exact ((fixed _ _).add (fresh _)).eq ((fixed _ _).add (fresh _)).succ
theorem comm (a b) : a +ₘ b = b +ₘ a := by
 apply inductionN (m:=m) (p:=fun b => a +ₘ b = b +ₘ a) _ _ _ b
 rotate_left
 · rw [m.ok.add0,m.zeroAdd]
 · intro i h;rw [m.ok.addS,m.succAdd,h]
 · exact ((fixed _ _).add (fresh _)).eq ((fresh _).add (fixed _ _))
theorem assoc (a b c) : (a +ₘ b) +ₘ c = a +ₘ (b +ₘ c) := by
 apply inductionN (m:=m) (p:=fun c => (a +ₘ b) +ₘ c = a +ₘ (b +ₘ c)) _ _ _ c
 rotate_left
 · rw [m.ok.add0,m.ok.add0]
 · intro i h;rw [m.ok.addS,m.ok.addS,m.ok.addS,h]
 · exact ((fixed _ _).add (fresh _)).eq ((fixed _ _).add ((fixed _ _).add (fresh _)))
theorem swap (a b c) : (a +ₘ b) +ₘ c = (a +ₘ c) +ₘ b := by rw [m.assoc,m.comm b c,m.assoc]
theorem cancel (a b c) (h : a +ₘ b = a +ₘ c) : b=c := by
 revert h
 apply inductionN (m:=m) (p:=fun a => a +ₘ b = a +ₘ c → b=c) _ _ _ a
 rotate_left
 · rw [m.zeroAdd,m.zeroAdd]; exact id
 · intro i k;rw [m.succAdd,m.succAdd]; exact fun e => k (m.ok.inj _ _ e)
 · exact (((fresh _).add (fixed _ _)).eq ((fresh _).add (fixed _ _))).imp ((fixed _ _).eq (fixed _ _))
theorem succMul (a b) : S a *ₘ b = (a *ₘ b) +ₘ b := by
 apply inductionN (m:=m) (p:=fun b => S a *ₘ b = (a *ₘ b) +ₘ b) _ _ _ b
 rotate_left
 · rw [m.ok.mul0,m.ok.mul0,m.ok.add0]
 · intro i h; rw [m.ok.mulS,m.ok.mulS,h,m.ok.addS,m.ok.addS,m.swap]
 · exact ((fixed _ _).mul (fresh _)).eq (((fixed _ _).mul (fresh _)).add (fresh _))

def Le (a b) := ∃ d, a +ₘ d = b
def Lt (a b) := m.Le (S a) b
theorem refl (a) : m.Le a a := ⟨Z,m.ok.add0 _⟩
theorem leAdd (a b) : m.Le a (a +ₘ b) := ⟨b,rfl⟩
theorem join {a b c} (h : m.Le a b) (k : m.Le b c) : m.Le a c := by
 obtain ⟨d,rfl⟩ := h
 obtain ⟨e,rfl⟩ := k
 exact ⟨_,(m.assoc _ _ _).symm⟩
theorem upLe {a b} (h : m.Le a b) : m.Le (S a) (S b) := by
 obtain ⟨d,rfl⟩ := h
 exact ⟨d,m.succAdd _ _⟩
theorem downLe {a b} (h : m.Le (S a) (S b)) : m.Le a b := by
 obtain ⟨d,e⟩ := h
 exact ⟨d,m.ok.inj _ _ ((m.succAdd _ _).symm.trans e)⟩
theorem nextLe (a) : m.Le a (S a) := ⟨S Z,by rw [m.ok.addS,m.ok.add0]⟩
theorem splitLe {a b} (h : m.Le a b) : a=b ∨ m.Lt a b := by
 obtain ⟨d,rfl⟩ := h
 rcases m.pred d with rfl|⟨e,rfl⟩
 · exact .inl (m.ok.add0 _).symm
 · exact .inr ⟨e,by rw [m.ok.addS,m.succAdd]⟩
theorem irrel (a) : ¬m.Lt a a := by
 rintro ⟨d,h⟩
 exact m.ok.ne d (m.cancel a _ _ (by rw [m.ok.addS,←m.succAdd,h,m.ok.add0]))
theorem compareLe (a b) : m.Le a b ∨ m.Lt b a := by
 apply inductionN (m:=m) (p:=fun a => m.Le a b ∨ m.Lt b a) _ _ _ a
 rotate_left
 · exact .inl ⟨b,m.zeroAdd _⟩
 · intro i h
   rcases h with h|h
   · rcases m.splitLe h with rfl|k
     · exact .inr (m.refl _)
     · exact .inl k
   · exact .inr (m.join h (m.nextLe _))
 · apply Def.or
   · apply ex
     exact ((fresh _).up.add (fresh _)).eq (fixed _ _)
   · apply ex
     exact ((fixed _ _).add (fresh _)).eq (fresh _).up

theorem minN {p : m.N → Prop} (good : SetP (base m) (fun _ => p)) (h : ∃ x,p x) :
    ∃ i, p i ∧ ∀ j, m.Lt j i → ¬p j := by
 apply Classical.byContradiction
 intro bad
 have bound : ∀ i, ∀ j, m.Lt j i → ¬p j := by
   apply inductionN (m:=m) (p:=fun i => ∀ j, m.Lt j i → ¬p j)
   · apply allN
     apply Def.imp _ good.up.neg
     apply ex
     exact ((fresh _).succ.up.add (fresh _)).eq (fresh _).up.up
   · rintro j ⟨d,e⟩
     exact (m.ok.ne _ ((m.succAdd _ _).symm.trans e)).elim
   · intro i ih j lt pj
     rcases m.splitLe (m.downLe lt) with rfl|k
     · exact bad ⟨j,pj,ih⟩
     · exact ih j k pj
 obtain ⟨j,pj⟩ := h
 exact bound (S j) j (m.refl _) pj

theorem monotoneSq {a b} (h : m.Le a b) : m.Le (a *ₘ a) (b *ₘ b) := by
 obtain ⟨d,rfl⟩ := h
 apply inductionN (m:=m) (p:=fun i => m.Le (a *ₘ a) ((a +ₘ i) *ₘ (a +ₘ i))) _ _ _ d
 rotate_left
 · rw [m.ok.add0];exact m.refl _
 · intro i ih; rw [m.ok.addS,m.ok.mulS,m.succMul]
   exact m.join ih (m.join (m.leAdd _ _) (m.leAdd _ _))
 · apply ex
   exact ((fixed _ _).add (fresh _)).eq
     (((fixed _ _).add (fresh _).up).mul ((fixed _ _).add (fresh _).up))

def J (a b) := S (S (((a +ₘ b) *ₘ (a +ₘ b)) +ₘ a))
theorem apart {a b c d} (h : m.Lt (a +ₘ b) (c +ₘ d)) : m.J a b ≠ m.J c d := by
 intro e
 have eq : (c +ₘ d) *ₘ (c +ₘ d) +ₘ c = (a +ₘ b) *ₘ (a +ₘ b) +ₘ a :=
   m.ok.inj _ _ (m.ok.inj _ _ e.symm)
 have k := m.join (m.monotoneSq h) (m.leAdd _ c)
 rw [eq,m.ok.mulS,m.succMul,m.ok.addS] at k
 apply m.irrel ((a +ₘ b) *ₘ (a +ₘ b) +ₘ a)
 apply m.join _ k
 apply m.upLe
 apply m.join _ (m.leAdd _ _)
 exact ⟨b,m.assoc _ _ _⟩
theorem inject {a b c d} (e : m.J a b = m.J c d) : a=c ∧ b=d := by
 have u : a +ₘ b = c +ₘ d := by
   rcases m.compareLe (a +ₘ b) (c +ₘ d) with h|h
   · exact (m.splitLe h).resolve_right (fun k => m.apart k e)
   · exact (m.apart h e.symm).elim
 have k : (a +ₘ b) *ₘ (a +ₘ b) +ₘ a = (c +ₘ d) *ₘ (c +ₘ d) +ₘ c := m.ok.inj _ _ (m.ok.inj _ _ e)
 rw [u] at k
 obtain rfl := m.cancel _ _ _ k
 exact ⟨rfl,m.cancel _ _ _ u⟩

variable {m} {c : Ctx m} {f g : c.X → m.N}
theorem Ctx.Num.pair (h : Num c f) (k : Num c g) : Num c (fun x => m.J (f x) (g x)) :=
 (((h.add k).mul (h.add k)).add h).succ.succ
theorem Ctx.Num.lt (h : Num c f) (k : Num c g) : Def c (fun x => m.Lt (f x) (g x)) := by
 apply ex
 exact (h.succ.up.add (fresh _)).eq k.up
end Second.Pres
