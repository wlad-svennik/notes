import March133
namespace Ranked133
open CountUp (pair unpair left_le)
open FixedFields (tail half)

theorem many (x k : Nat) (m : M) (ht : (unpair x).1 = k+2) :
    stop m (fetch x).1 = false ∧ 12*k+12 ≤ (step m (fetch x).1).s.length := by
  simp [fetch,ht,stop,axlen]

theorem clear {m : M} {x : Nat} {w : Word} {r : Nat}
    (e : Ends m x w r) (h : tail (tail x)+2 ≤ (unpair x).1) : r=0 := by
  obtain ⟨k,hk⟩ : ∃ k, (unpair x).1 = k+2 := ⟨(unpair x).1-2,by omega⟩
  have ⟨hn,hl⟩ := many x k m hk
  cases e with
  | last b => rw [hn] at b; contradiction
  | more _ p =>
    have hr := fetch_two x
    exact p.safe (by omega)

def player : FixedFields.Player where
  residue x := (play initial x).2
  small x := (valid initial x).twice
  clear x := clear (valid initial x)
def cursor := FixedFields.cursor player
def commands (b n : Nat) := (play initial (cursor b n)).1

theorem base (b : Nat) : cursor b b = b := FixedFields.seed _ _

theorem advanceCursor {b n} (lo : b ≤ n) :
    cursor b (n+1) = n+1+(play initial (cursor b n)).2 :=
  FixedFields.active _ _ lo

theorem nonempty (b n : Nat) : 0 < (commands b n).length := by
  have e := valid initial (cursor b n)
  unfold commands
  generalize (play initial (cursor b n)).2 = r at e
  generalize (play initial (cursor b n)).1 = w at e ⊢
  cases e <;> simp

def serialAt (t : Nat) : Word → Nat
  | [] => t
  | c::w => put c (serialAt t w)

theorem bigAt {t : Nat} (ht : 3 ≤ t) (w : Word) : w.length + t ≤ serialAt t w := by
  induction w with
  | nil => simp [serialAt]
  | cons c w ih =>
    have e := fetch_two (put c (serialAt t w))
    rw [fetch_put] at e
    have p := half (tail (put c (serialAt t w)))
    have q := half (put c (serialAt t w))
    simp only [serialAt,List.length_cons] at *
    omega

theorem frontAt {t : Nat} {m : M} {u w : Word} {r : Nat} (g : Ends m (serialAt t u) w r)
    (h : u.length ≤ m.s.length) : ∃ z, w = u ++ z := by
  induction u generalizing m w with
  | nil => exact ⟨w,rfl⟩
  | cons c u ih =>
    have q := fetch_put c (serialAt t u)
    have p : stop m c = false := noempty (by intro e;rw [e] at h;simp at h) c
    rw [serialAt] at g
    cases g with
    | last e => rw [q] at e; simp [p] at e
    | more _ f =>
      rw [q] at f ⊢
      have b := drop_le m c
      have k : u.length ≤ (step m c).s.length := by rw [List.length_cons] at h;omega
      obtain ⟨z,rfl⟩ := ih f k
      exact ⟨z,rfl⟩

def load (k : Nat) : Cmd := .ax 0 (k+1)
theorem exact_code (k : Nat) : put (load k) k = FixedFields.Q k := by
  unfold load FixedFields.Q
  rw [put,show k+1+2=k+3 by omega]

theorem sync (b k : Nat) (h : 3≤k) : cursor b (put (load k) k) = put (load k) k := by
  rw [exact_code]
  exact FixedFields.quartic _ _ h


def serial := serialAt 3

theorem pack_big (w : Word) : w.length + 3 ≤ serial w := bigAt (Nat.le_refl _) w
theorem front {m : M} {u w : Word} {r : Nat} (g : Ends m (serial u) w r)
    (h : u.length ≤ m.s.length) : ∃ z, w = u ++ z := frontAt g h

/-- Choose a terminal field; no extra command is required. -/
def trailer (w : Word) (b : Nat) := if b ≤ serial w then 3 else max 3 b
def code (w : Word) (b : Nat) := serialAt (trailer w b) w
def address (w : Word) (b : Nat) :=
  let k := code w b
  put (load k) k

theorem boundCode (w : Word) (b : Nat) :
    w.length + 3 ≤ code w b ∧ b ≤ code w b := by
  unfold code trailer
  split
  · rename_i h
    exact ⟨pack_big w,h⟩
  · have h := bigAt (t:=max 3 b) (by omega) w
    omega

theorem deliver (w : Word) (start b : Nat) :
    b ≤ address w b ∧ ∃ v c, commands start (address w b) = c::(w ++ v) := by
  let k := code w b
  have ⟨h,hb⟩ := boundCode w b
  have hk : 3 ≤ k := by unfold k;omega
  let n := put (load k) k
  have sn : cursor start n = n := sync start k hk
  change b ≤ n ∧ ∃ v c, commands start n = c::(w ++ v)
  constructor
  · unfold n
    rw [exact_code,FixedFields.Q]
    apply Nat.le_trans _ (left_le _ _)
    unfold k
    omega
  unfold commands
  rw [sn]
  have f := valid initial n
  generalize (play initial n).1 = v at f ⊢
  generalize (play initial n).2 = r at f
  have q : fetch n = (load k,k) := fetch_put (load k) k
  cases f with
  | last e => rw [q] at e; contradiction
  | more _ e =>
    rw [q] at e ⊢
    have p : w.length ≤ (step initial (load k)).s.length := by
      unfold load
      rw [axlen]
      unfold k
      omega
    obtain ⟨z,rfl⟩ := frontAt (t:=trailer w b) (u:=w) e p
    exact ⟨z,load k,rfl⟩

theorem containsLate (u : Word) (b : Nat) :
    ∃ n v c, b ≤ n ∧ commands b n = c :: (u ++ v) := by
  obtain ⟨hn,v,c,g⟩ := deliver u b b
  exact ⟨address u b,v,c,hn,g⟩

#print axioms clear
#print axioms sync
#print axioms boundCode
#print axioms deliver
#print axioms containsLate
end Ranked133
