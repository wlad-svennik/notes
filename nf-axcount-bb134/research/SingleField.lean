import Compile133

/- R. Gutin. Single-field scripts for the NF-family proof search.
   The existing arithmetic step is used only at three families of commands. -/
namespace SingleField
open Ranked133 Gate42
open CountUp (E)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

abbrev Script := List Nat
def opcode : Nat → Cmd
  | 0 => .man 1
  | 1 => .mode 0
  | k+2 => .ax 0 k

def exec (m : M) (l : Script) := run m (l.map opcode)
@[simp] theorem cat (m : M) (x y : Script) :
    exec m (x ++ y) = exec (exec m x) y := by simp [exec]

def sweep : Script := [2,1,1,1,1,1,1]
def push : Script := sweep ++ sweep ++ [1]
def expose : Script := sweep ++ [1]

theorem sweep_ok (t l h p) : exec ⟨t,l,h,p⟩ sweep = ⟨0,t::l,E 0 h,0⟩ := by
  simp [exec, sweep, opcode, run, step, feed, gen, chunk]

theorem push_ok (t l h p) : exec ⟨t,l,h,p⟩ push = ⟨0,t::l,0,0⟩ := by
  rw [push,cat,cat,sweep_ok,sweep_ok]
  simp [exec,opcode,run,step,feed]

theorem expose_ok (t l h p) : exec ⟨t,l,h,p⟩ expose = ⟨0,l,t,0⟩ := by
  rw [expose,cat,sweep_ok]
  simp [exec,opcode,run,step,feed]

def zeros : Nat → Script
  | 0 => []
  | n+1 => zeros n ++ push
def pass (n : Nat) : Script := List.replicate n 0

theorem zeros_ok (n l h) :
    exec ⟨0,l,h,0⟩ (zeros n) = ⟨0,List.replicate n 0 ++ l,if n = 0 then h else 0,0⟩ := by
  induction n with
  | zero => simp [exec,zeros,run]
  | succ n ih => rw [zeros,cat,ih,push_ok]; simp [List.replicate_succ]

theorem skip (n t l h p) :
    exec ⟨t,List.replicate n 0 ++ l,h,p⟩ (pass n) =
    ⟨t,l,if n = 0 then h else 0,p+n⟩ := by
  induction n generalizing p h with
  | zero => simp [pass,exec,run]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,pass,List.replicate_succ]
    change exec ⟨t,List.replicate n 0 ++ l,0,p+1⟩ (pass n) = _
    rw [ih]
    simp
    omega

theorem argument (n l) :
    exec ⟨0,l,0,0⟩ (zeros n ++ pass n) = ⟨0,l,0,n⟩ := by
  rw [cat,zeros_ok,skip]
  simp

def front : Script := [2,1,1,1,1,1]
theorem front_ok (t l h p) :
    ∃ y, exec ⟨t,l,h,p⟩ front = ⟨0,E 0 h::t::l,y,0⟩ := by
  simp [exec,front,opcode,run,step,feed,gen,chunk]

def promote : Nat → Script
  | 0 => expose
  | n+1 => front ++ zeros n ++ pass n ++ [0,1]

theorem promote_ok (t l h p) : exec ⟨t,l,h,p⟩ (promote h) = ⟨h,l,t,0⟩ := by
  cases h with
  | zero => exact expose_ok _ _ _ _
  | succ n =>
    obtain ⟨y,hy⟩ := front_ok t l (n+1) p
    rw [promote,cat,cat,cat,hy,zeros_ok,skip]
    simp [exec,opcode,run,step,feed]

theorem clear (x l h p) :
    exec ⟨x,l,h,p⟩ (expose ++ promote x) = ⟨x,l,0,0⟩ := by
  rw [cat,expose_ok,promote_ok]

theorem discard (t x : Nat) (l r : List Nat) (h p : Nat) :
    exec ⟨t,l ++ x::r,h,p⟩ (pass (l.length+1)) = ⟨t,r,x,p+(l.length+1)⟩ := by
  induction l generalizing h p with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,List.length_cons,pass,List.replicate_succ]
    change exec ⟨t,l ++ x::r,a,p+1⟩ (pass (l.length+1)) = _
    rw [ih]
    congr 1
    omega

def Builds (x : Nat) := ∃ w : Script, ∀ t s h p, exec ⟨t,s,h,p⟩ w = ⟨x,t::s,0,0⟩

def tidy (x : Nat) := expose ++ promote x

theorem zeros_succ (n) : zeros (n+1) = push ++ zeros n := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    rw [zeros, ih, List.append_assoc, ←zeros, ih]

theorem padBuild {x} {v : Script}
    (hv : ∀ t s h p, exec ⟨t,s,h,p⟩ v = ⟨x,t::s,0,0⟩) (n t : Nat) (l : List Nat) :
    exec ⟨t,l,0,0⟩ (zeros n ++ v) = ⟨x,List.replicate n 0 ++ t::l,0,0⟩ := by
  cases n with
  | zero => exact hv t l 0 0
  | succ n =>
    rw [zeros_succ,cat,cat,push_ok,zeros_ok,hv,List.replicate_succ,List.cons_append]

theorem compile {x} (hx : Generated x) : Builds x := by
  induction hx with
  | zero => exact ⟨push,push_ok⟩
  | row a u c x hc h =>
    obtain ⟨r,rfl⟩ : ∃ r, c = r+1 := ⟨c-1,by omega⟩
    have hs := Ranked133.select (x:=x) (a:=a) (u:=u) 0 r (by rwa [Nat.zero_add])
    obtain ⟨l,r',eq⟩ := List.append_of_mem hs
    refine ⟨push ++ (zeros u ++ pass u) ++ [(a+r)+2] ++ pass l.length ++
      promote x ++ pass ((r' ++ [E 0 0]).length+1) ++ tidy x, ?_⟩
    intro t s k p
    rw [cat,cat,cat,cat,cat,cat,push_ok,argument]
    have take : exec (feed 0 (gen 0 u (a+r) ++ E 0 0::0::t::s)) (pass l.length) =
        ⟨0,r' ++ E 0 0::0::t::s,x,l.length⟩ := by
      rw [eq,List.append_assoc,List.cons_append]
      cases l with
      | nil => rfl
      | cons j l =>
        change exec ⟨0,l ++ x::(r' ++ E 0 0::0::t::s),j,0⟩ (pass (l.length+1)) = _
        rw [discard, Nat.zero_add]
        rfl
    change exec (exec (exec (exec (feed 0 (gen 0 (u+0) (a+r) ++ E 0 0::0::t::s))
       (pass l.length)) (promote x)) _) _ = _
    rw [Nat.add_zero,take,promote_ok]
    have hd := discard x 0 (r' ++ [E 0 0]) (t::s) 0 0
    rw [List.append_assoc,List.cons_append,List.nil_append] at hd
    rw [hd,tidy,clear]
  | @det a b _ _ g f =>
    cases b with
    | zero => exact ⟨push,push_ok⟩
    | succ n =>
      obtain ⟨v,hv⟩ := f
      obtain ⟨w,hw⟩ := g
      -- Save the implication and insert n spacers, retaining a fresh top.
      refine ⟨push ++ w ++ (zeros n ++ v) ++ pass (n+1) ++ [1], ?_⟩
      intro t s h p
      rw [cat,cat,cat,cat _ push w,push_ok,hw,padBuild hv]
      have hd := discard a (E a (n+1)) (List.replicate n 0) (0::t::s) 0 0
      rw [List.length_replicate,Nat.zero_add] at hd
      rw [hd]
      simp [exec,opcode,run,step,feed]

theorem detects : Generated 2 ↔ ∃ w : Script, ∀ m, Hit m (w.map opcode) := by
  constructor
  · intro hp
    obtain ⟨v,hv⟩ := compile hp
    refine ⟨v ++ expose ++ [0], ?_⟩
    rintro ⟨t,s,h,p⟩
    refine ⟨(v ++ expose).map opcode,[],1,by simp [opcode],?_⟩
    change (exec ⟨t,s,h,p⟩ (v ++ expose)).h = 2
    rw [cat,hv,expose_ok]
  · rintro ⟨w,hw⟩
    exact hit_sound (m:=⟨0,[],0,0⟩) ⟨zproof,zproof,by simp⟩ (hw _)
#print axioms detects
end SingleField
