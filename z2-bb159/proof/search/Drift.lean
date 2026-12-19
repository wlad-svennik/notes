import Classic
import Unary

/- The trial is obtained from the published table, with the last
   working state deleted and the halt label renumbered. -/
namespace Trial158
open NFCS.Binary
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def trial : Table := ⟨((((compact.rows.pop.pop).setIfInBounds 80
  ⟨false, .left, 120⟩).setIfInBounds 241 ⟨true, .left, 133⟩).setIfInBounds
  254 ⟨true, .left, 69⟩).setIfInBounds 88 ⟨false, .left, 158⟩⟩
theorem count : trial.states = 158 := by decide +kernel

def init : Config := ⟨0,0,0⟩
abbrev view (s : Unary.Cell) : Config := ⟨s.q,Unary.val s.l,Unary.val s.r⟩
def tick (s : Unary.Cell) : Unary.Cell :=
  if s.q < trial.states then
    let i := trial.fetch s.q (Unary.top s.r).toNat
    match i.move with
    | .right => Unary.rt i.next (i.write :: s.l) s.r.tail
    | .left => Unary.lt i.next s.l (i.write :: s.r.tail)
  else s

theorem agrees (s : Unary.Cell) : step trial (view s) = view (tick s) := by
  rcases s with ⟨q,l,r⟩
  simp only [step,view,tick,Unary.low,Unary.high]
  split
  · cases e : (trial.fetch q (Unary.top r).toNat).move <;>
      simp [Unary.lt,Unary.rt,Unary.val,Nat.add_comm]
  · rfl

def many : Nat → Unary.Cell → Unary.Cell
  | 0, s => s
  | n+1, s => many n (tick s)

theorem simulate (n) (s : Unary.Cell) : run trial n (view s) = view (many n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [run,agrees,ih]; rfl

def edge (r : List Bool) : Config := ⟨127,0,Unary.val (false::r)⟩
theorem first : run trial 49 init = edge [true,false,false,true,false,false,false,true,
    false,true,false,true,true,false,false,true] := by decide +kernel
def safe : Nat → Unary.Cell → Bool
  | 0, _ => true
  | n+1, s => !s.r.isEmpty && safe n (tick s)

def extend (s : Unary.Cell) (r : List Bool) : Unary.Cell := ⟨s.q,s.l,s.r ++ r⟩
theorem extend_tick (s : Unary.Cell) (r : List Bool) (h : s.r.isEmpty = false) :
    tick (extend s r) = extend (tick s) r := by
  rcases s with ⟨q,l,_|⟨a,b⟩⟩
  · contradiction
  · by_cases p : q < trial.states
    · simp only [tick,extend,List.cons_append,List.tail_cons,Unary.top,List.headD_cons,p,ite_true]
      cases e : (trial.fetch q a.toNat).move <;> rfl
    · simp [tick,extend,p]

theorem extend_many (n : Nat) (s : Unary.Cell) (r : List Bool) (h : safe n s = true) :
    many n (extend s r) = extend (many n s) r := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [safe,Bool.and_eq_true,Bool.not_eq_true'] at h
    rw [many,extend_tick s r h.1,ih _ h.2,many]

def seed : Unary.Cell := ⟨127,[],[false]⟩
def marks : List Bool := [true,false,false,true,false,false,false,true,false,true]
theorem finite :
    safe 22 seed = true ∧ (many 22 seed).q = 127 ∧ Unary.val (many 22 seed).l = 0 ∧
    (many 22 seed).r = false :: marks := by decide +kernel

theorem block (r : List Bool) :
    run trial 22 (edge r) = edge (marks ++ r) := by
  change run trial 22 (view (extend seed r)) = _
  rw [simulate,extend_many _ _ _ finite.1]
  simp only [view,extend,finite.2.1,finite.2.2.1,finite.2.2.2,List.cons_append,edge]

theorem repeats (k : Nat) : ∃ r, run trial (49 + 22*k) init = edge r := by
  induction k with
  | zero => exact ⟨_,first⟩
  | succ k ih =>
    obtain ⟨r,h⟩ := ih
    rw [Nat.mul_succ,← Nat.add_assoc,run_add,h,block]
    exact ⟨_,rfl⟩

theorem growth (c : Config) : (step trial c).left < 2*(c.left+1) := by
  unfold step
  split
  · dsimp
    split
    · cases h : (trial.fetch c.q (c.right % 2)).write <;> simp <;> omega
    · dsimp; omega
  · omega

theorem small (c : Config) (e : c.left = 0) (n : Nat) : (run trial n c).left < 2^n := by
  induction n with
  | zero => simp [run,e]
  | succ n ih =>
    have g := growth (run trial n c)
    rw [run_add,Nat.pow_succ]
    change (step trial (run trial n c)).left < _
    omega

theorem bounded (n : Nat) : (run trial n init).left < 2^49 := by
  by_cases h : n < 49
  · exact Nat.lt_of_lt_of_le (small init rfl n) (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt h))
  obtain ⟨r,hr⟩ := repeats ((n-49)/22)
  have e : n = 49 + 22*((n-49)/22) + (n-49)%22 := by omega
  rw [e,run_add,hr]
  exact Nat.lt_of_lt_of_le (small (edge r) rfl _) (Nat.pow_le_pow_right (by decide) (by omega))

theorem misses_checkpoint (n : Nat) :
    run trial n init ≠ ⟨127,126633165554229451143449246932340679262491379966069161438959446376724670620869132039177814234135655854743094106077312317126553191153224927771255813654148927041674064588607323860,9891⟩ := by
  intro h
  have b := bounded n
  rw [h] at b
  exact (by decide : ¬ (126633165554229451143449246932340679262491379966069161438959446376724670620869132039177814234135655854743094106077312317126553191153224927771255813654148927041674064588607323860 : Nat) < 2^49) b

theorem never_halts : ¬ Halts trial init := by
  rintro ⟨k,h⟩
  obtain ⟨r,hr⟩ := repeats k
  have e : 49 + 22*k = k + (49 + 21*k) := by omega
  rw [e,run_add,run_from_halt trial _ h] at hr
  rw [hr,count] at h
  exact (by decide : (127 : Nat) ≠ 158) h
#print axioms misses_checkpoint
#print axioms never_halts
end Trial158
