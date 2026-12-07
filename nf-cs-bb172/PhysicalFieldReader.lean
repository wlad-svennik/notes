import BoundReader
import InputFrame
import WindowNormalization
import CommandReturn
import EngineInstances

namespace NFCS.Binary.Reader
open NFCS.FieldReader (State)
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
set_option Elab.async false

def address : Nat → Nat × Nat
  | 8 => (0,275702540664831)
  | 9 => (12,275633821188095)
  | 10 => (22,275616641318911)
  | 12 => (20,275582281580543)
  | 13 => (14,275599461449727)
  | 15 => (20,275152784850943)
  | 16 => (10,275427662757887)
  | 17 => (22,274603029037055)
  | _ => (0,275702540664831)

/-- The preserved register arguments and the untouched right-hand tape are arbitrary. -/
def atSource (top cache stack carry param tail pad : Nat) (s : State) : Config :=
  let (q,w) := address s.pc
  faceLeft q (Engine.frame pad [s.stream,top,s.out,cache,s.left,stack,carry,param])
    (programWord w tail)

def Implements (t : Table) := ∀ top cache stack carry param tail pad s,
  ∃ p, Reaches t (atSource top cache stack carry param tail pad s)
    (atSource top cache stack carry param tail p (FieldReader.step s))

theorem lifts (t : Table) (impl : Implements t) {a b : State}
    (path : FieldReader.Reaches a b) (top cache stack carry param tail pad : Nat) :
    ∃ p, Reaches t (atSource top cache stack carry param tail pad a)
      (atSource top cache stack carry param tail p b) := by
  induction path generalizing pad with
  | done _ => exact ⟨pad,.refl _ _⟩
  | more _ ih =>
    obtain ⟨p,h⟩ := impl top cache stack carry param tail pad _
    obtain ⟨k,hk⟩ := ih p
    exact ⟨k,h.trans hk⟩

private theorem ten166Transfer8b0 (l r : Nat) :
    Reaches ten166 ⟨26,l,programWord 275702540664831 r⟩ (faceLeft 12 l (programWord 275633821188095 r)) :=
  packed_reaches (.inside 26 0 0 49 275702540664831) (.pastLeft 12 49 275633821188095)
    (a:=windowAt 26 0 49 275702540664831) (b:=windowAt 12 (-1) 49 275633821188095) (by decide +kernel) (by decide +kernel)
    (windowRun_sound ten166 (n:=107) (by decide +kernel)) l r

private theorem ten166Transfer8b1 (l r : Nat) :
    Reaches ten166 ⟨27,l,programWord 275702540664831 r⟩ (faceLeft 20 l (programWord 275152784850943 r)) :=
  packed_reaches (.inside 27 0 0 49 275702540664831) (.pastLeft 20 49 275152784850943)
    (a:=windowAt 27 0 49 275702540664831) (b:=windowAt 20 (-1) 49 275152784850943) (by decide +kernel) (by decide +kernel)
    (windowRun_sound ten166 (n:=103) (by decide +kernel)) l r

private theorem ten166Transfer9b0 (l r : Nat) :
    Reaches ten166 ⟨26,l,programWord 275633821188095 r⟩ (faceLeft 22 l (programWord 275616641318911 r)) :=
  packed_reaches (.inside 26 0 0 49 275633821188095) (.pastLeft 22 49 275616641318911)
    (a:=windowAt 26 0 49 275633821188095) (b:=windowAt 22 (-1) 49 275616641318911) (by decide +kernel) (by decide +kernel)
    (windowRun_sound ten166 (n:=109) (by decide +kernel)) l r

private theorem ten166Transfer15b0 (l r : Nat) :
    Reaches ten166 ⟨26,l,programWord 275152784850943 r⟩ (faceLeft 10 l (programWord 275427662757887 r)) :=
  packed_reaches (.inside 26 0 0 49 275152784850943) (.pastLeft 10 49 275427662757887)
    (a:=windowAt 26 0 49 275152784850943) (b:=windowAt 10 (-1) 49 275427662757887) (by decide +kernel) (by decide +kernel)
    (windowRun_sound ten166 (n:=103) (by decide +kernel)) l r

private theorem ten166Transfer15b1 (l r : Nat) :
    Reaches ten166 ⟨27,l,programWord 275152784850943 r⟩ (faceLeft 22 l (programWord 274603029037055 r)) :=
  packed_reaches (.inside 27 0 0 49 275152784850943) (.pastLeft 22 49 274603029037055)
    (a:=windowAt 27 0 49 275152784850943) (b:=windowAt 22 (-1) 49 274603029037055) (by decide +kernel) (by decide +kernel)
    (windowRun_sound ten166 (n:=101) (by decide +kernel)) l r

private theorem ten166Transfer10b0 (l r : Nat) :
    Reaches ten166 ⟨26,l,programWord 275616641318911 r⟩ (faceLeft 0 l (programWord 275702540664831 r)) :=
  packed_reaches (.inside 26 0 0 49 275616641318911) (.pastLeft 0 49 275702540664831)
    (a:=windowAt 26 0 49 275616641318911) (b:=windowAt 0 (-1) 49 275702540664831) (by decide +kernel) (by decide +kernel)
    (windowRun_sound ten166 (n:=177) (by decide +kernel)) l r

private theorem ten166Transfer10b1 (l r : Nat) :
    Reaches ten166 ⟨27,l,programWord 275616641318911 r⟩ (faceLeft 20 l (programWord 275582281580543 r)) :=
  packed_reaches (.inside 27 0 0 49 275616641318911) (.pastLeft 20 49 275582281580543)
    (a:=windowAt 27 0 49 275616641318911) (b:=windowAt 20 (-1) 49 275582281580543) (by decide +kernel) (by decide +kernel)
    (windowRun_sound ten166 (n:=113) (by decide +kernel)) l r

private theorem ten166Transfer16b0 (l r : Nat) :
    Reaches ten166 ⟨26,l,programWord 275427662757887 r⟩ (faceLeft 20 l (programWord 275152784850943 r)) :=
  packed_reaches (.inside 26 0 0 49 275427662757887) (.pastLeft 20 49 275152784850943)
    (a:=windowAt 26 0 49 275427662757887) (b:=windowAt 20 (-1) 49 275152784850943) (by decide +kernel) (by decide +kernel)
    (windowRun_sound ten166 (n:=103) (by decide +kernel)) l r

private theorem ten166Transfer12b0 (l r : Nat) :
    Reaches ten166 ⟨26,l,programWord 275582281580543 r⟩ (faceLeft 14 l (programWord 275599461449727 r)) :=
  packed_reaches (.inside 26 0 0 49 275582281580543) (.pastLeft 14 49 275599461449727)
    (a:=windowAt 26 0 49 275582281580543) (b:=windowAt 14 (-1) 49 275599461449727) (by decide +kernel) (by decide +kernel)
    (windowRun_sound ten166 (n:=109) (by decide +kernel)) l r

private theorem ten166Transfer12b1 (l r : Nat) :
    Reaches ten166 ⟨27,l,programWord 275582281580543 r⟩ (faceLeft 0 l (programWord 275702540664831 r)) :=
  packed_reaches (.inside 27 0 0 49 275582281580543) (.pastLeft 0 49 275702540664831)
    (a:=windowAt 27 0 49 275582281580543) (b:=windowAt 0 (-1) 49 275702540664831) (by decide +kernel) (by decide +kernel)
    (windowRun_sound ten166 (n:=135) (by decide +kernel)) l r

private theorem ten166Transfer13b0 (l r : Nat) :
    Reaches ten166 ⟨26,l,programWord 275599461449727 r⟩ (faceLeft 20 l (programWord 275582281580543 r)) :=
  packed_reaches (.inside 26 0 0 49 275599461449727) (.pastLeft 20 49 275582281580543)
    (a:=windowAt 26 0 49 275599461449727) (b:=windowAt 20 (-1) 49 275582281580543) (by decide +kernel) (by decide +kernel)
    (windowRun_sound ten166 (n:=113) (by decide +kernel)) l r

theorem ten166_implements : Implements ten166 := by
  intro top cache stack carry param tail pad s
  obtain ⟨pc,left,out,stream⟩ := s
  match pc with
  | 8 =>
    cases stream with
    | zero =>
      have op := ten166_zeroDecrement [] [top,out,cache,left,stack,carry,param] (by change 0 < 8; decide) pad (programWord 275702540664831 tail)
      exact ⟨pad,op.trans (ten166Transfer8b1 _ tail)⟩
    | succ v =>
      have op := ten166_positiveDecrement [] [top,out,cache,left,stack,carry,param] (by change 0 < 8; decide) pad v (137851270332415+281474976710656*tail)
      have word : 2*(137851270332415+281474976710656*tail)+1 = programWord 275702540664831 tail := by unfold programWord; omega
      rw [word] at op
      exact ⟨pad+1,op.trans (ten166Transfer8b0 _ tail)⟩
  | 9 =>
    have op := ten166_increment [stream,top] [cache,left,stack,carry,param] (by change 2 < 8; decide) pad out (137816910594047+281474976710656*tail)
    have word : 2*(137816910594047+281474976710656*tail)+1 = programWord 275633821188095 tail := by unfold programWord; omega
    rw [word] at op
    exact ⟨pad+1,op.trans (ten166Transfer9b0 _ tail)⟩
  | 10 =>
    cases left with
    | zero =>
      have op := ten166_zeroDecrement [stream,top,out,cache] [stack,carry,param] (by change 4 < 8; decide) pad (programWord 275616641318911 tail)
      exact ⟨pad,op.trans (ten166Transfer10b1 _ tail)⟩
    | succ v =>
      have op := ten166_positiveDecrement [stream,top,out,cache] [stack,carry,param] (by change 4 < 8; decide) pad v (137808320659455+281474976710656*tail)
      have word : 2*(137808320659455+281474976710656*tail)+1 = programWord 275616641318911 tail := by unfold programWord; omega
      rw [word] at op
      exact ⟨pad+1,op.trans (ten166Transfer10b0 _ tail)⟩
  | 12 =>
    cases out with
    | zero =>
      have op := ten166_zeroDecrement [stream,top] [cache,left,stack,carry,param] (by change 2 < 8; decide) pad (programWord 275582281580543 tail)
      exact ⟨pad,op.trans (ten166Transfer12b1 _ tail)⟩
    | succ v =>
      have op := ten166_positiveDecrement [stream,top] [cache,left,stack,carry,param] (by change 2 < 8; decide) pad v (137791140790271+281474976710656*tail)
      have word : 2*(137791140790271+281474976710656*tail)+1 = programWord 275582281580543 tail := by unfold programWord; omega
      rw [word] at op
      exact ⟨pad+1,op.trans (ten166Transfer12b0 _ tail)⟩
  | 13 =>
    have op := ten166_increment [stream,top,out,cache] [stack,carry,param] (by change 4 < 8; decide) pad left (137799730724863+281474976710656*tail)
    have word : 2*(137799730724863+281474976710656*tail)+1 = programWord 275599461449727 tail := by unfold programWord; omega
    rw [word] at op
    exact ⟨pad+1,op.trans (ten166Transfer13b0 _ tail)⟩
  | 15 =>
    cases out with
    | zero =>
      have op := ten166_zeroDecrement [stream,top] [cache,left,stack,carry,param] (by change 2 < 8; decide) pad (programWord 275152784850943 tail)
      exact ⟨pad,op.trans (ten166Transfer15b1 _ tail)⟩
    | succ v =>
      have op := ten166_positiveDecrement [stream,top] [cache,left,stack,carry,param] (by change 2 < 8; decide) pad v (137576392425471+281474976710656*tail)
      have word : 2*(137576392425471+281474976710656*tail)+1 = programWord 275152784850943 tail := by unfold programWord; omega
      rw [word] at op
      exact ⟨pad+1,op.trans (ten166Transfer15b0 _ tail)⟩
  | 16 =>
    have op := ten166_increment [] [top,out,cache,left,stack,carry,param] (by change 0 < 8; decide) pad stream (137713831378943+281474976710656*tail)
    have word : 2*(137713831378943+281474976710656*tail)+1 = programWord 275427662757887 tail := by unfold programWord; omega
    rw [word] at op
    exact ⟨pad+1,op.trans (ten166Transfer16b0 _ tail)⟩
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 11 | 14 | _+17 => exact ⟨pad,.refl _ _⟩

/-- On any supplied finite tape, the actual binary table decodes the first
Cantor pair, with no bound on the proof number or either field. -/
theorem ten166_reads_first_field (a b k : Nat) :
    ∃ p, Reaches ten166 (proofInput (NF192.Numerical.pair a b) k)
      (atSource 0 0 0 0 0 (returnBlocks k) p ⟨17,a,0,b⟩) := by
  rw [proofInput_is_frame]
  exact lifts ten166 ten166_implements (FieldReader.reads_field a b) 0 0 0 0 0 (returnBlocks k) 0

#print axioms ten166_reads_first_field

private theorem nine166Transfer8b0 (l r : Nat) :
    Reaches nine166 ⟨26,l,programWord 275702540664831 r⟩ (faceLeft 12 l (programWord 275633821188095 r)) :=
  packed_reaches (.inside 26 0 0 49 275702540664831) (.pastLeft 12 49 275633821188095)
    (a:=windowAt 26 0 49 275702540664831) (b:=windowAt 12 (-1) 49 275633821188095) (by decide +kernel) (by decide +kernel)
    (windowRun_sound nine166 (n:=107) (by decide +kernel)) l r

private theorem nine166Transfer8b1 (l r : Nat) :
    Reaches nine166 ⟨27,l,programWord 275702540664831 r⟩ (faceLeft 20 l (programWord 275152784850943 r)) :=
  packed_reaches (.inside 27 0 0 49 275702540664831) (.pastLeft 20 49 275152784850943)
    (a:=windowAt 27 0 49 275702540664831) (b:=windowAt 20 (-1) 49 275152784850943) (by decide +kernel) (by decide +kernel)
    (windowRun_sound nine166 (n:=103) (by decide +kernel)) l r

private theorem nine166Transfer9b0 (l r : Nat) :
    Reaches nine166 ⟨26,l,programWord 275633821188095 r⟩ (faceLeft 22 l (programWord 275616641318911 r)) :=
  packed_reaches (.inside 26 0 0 49 275633821188095) (.pastLeft 22 49 275616641318911)
    (a:=windowAt 26 0 49 275633821188095) (b:=windowAt 22 (-1) 49 275616641318911) (by decide +kernel) (by decide +kernel)
    (windowRun_sound nine166 (n:=109) (by decide +kernel)) l r

private theorem nine166Transfer15b0 (l r : Nat) :
    Reaches nine166 ⟨26,l,programWord 275152784850943 r⟩ (faceLeft 10 l (programWord 275427662757887 r)) :=
  packed_reaches (.inside 26 0 0 49 275152784850943) (.pastLeft 10 49 275427662757887)
    (a:=windowAt 26 0 49 275152784850943) (b:=windowAt 10 (-1) 49 275427662757887) (by decide +kernel) (by decide +kernel)
    (windowRun_sound nine166 (n:=103) (by decide +kernel)) l r

private theorem nine166Transfer15b1 (l r : Nat) :
    Reaches nine166 ⟨27,l,programWord 275152784850943 r⟩ (faceLeft 22 l (programWord 274603029037055 r)) :=
  packed_reaches (.inside 27 0 0 49 275152784850943) (.pastLeft 22 49 274603029037055)
    (a:=windowAt 27 0 49 275152784850943) (b:=windowAt 22 (-1) 49 274603029037055) (by decide +kernel) (by decide +kernel)
    (windowRun_sound nine166 (n:=97) (by decide +kernel)) l r

private theorem nine166Transfer10b0 (l r : Nat) :
    Reaches nine166 ⟨26,l,programWord 275616641318911 r⟩ (faceLeft 0 l (programWord 275702540664831 r)) :=
  packed_reaches (.inside 26 0 0 49 275616641318911) (.pastLeft 0 49 275702540664831)
    (a:=windowAt 26 0 49 275616641318911) (b:=windowAt 0 (-1) 49 275702540664831) (by decide +kernel) (by decide +kernel)
    (windowRun_sound nine166 (n:=177) (by decide +kernel)) l r

private theorem nine166Transfer10b1 (l r : Nat) :
    Reaches nine166 ⟨27,l,programWord 275616641318911 r⟩ (faceLeft 20 l (programWord 275582281580543 r)) :=
  packed_reaches (.inside 27 0 0 49 275616641318911) (.pastLeft 20 49 275582281580543)
    (a:=windowAt 27 0 49 275616641318911) (b:=windowAt 20 (-1) 49 275582281580543) (by decide +kernel) (by decide +kernel)
    (windowRun_sound nine166 (n:=113) (by decide +kernel)) l r

private theorem nine166Transfer16b0 (l r : Nat) :
    Reaches nine166 ⟨26,l,programWord 275427662757887 r⟩ (faceLeft 20 l (programWord 275152784850943 r)) :=
  packed_reaches (.inside 26 0 0 49 275427662757887) (.pastLeft 20 49 275152784850943)
    (a:=windowAt 26 0 49 275427662757887) (b:=windowAt 20 (-1) 49 275152784850943) (by decide +kernel) (by decide +kernel)
    (windowRun_sound nine166 (n:=103) (by decide +kernel)) l r

private theorem nine166Transfer12b0 (l r : Nat) :
    Reaches nine166 ⟨26,l,programWord 275582281580543 r⟩ (faceLeft 14 l (programWord 275599461449727 r)) :=
  packed_reaches (.inside 26 0 0 49 275582281580543) (.pastLeft 14 49 275599461449727)
    (a:=windowAt 26 0 49 275582281580543) (b:=windowAt 14 (-1) 49 275599461449727) (by decide +kernel) (by decide +kernel)
    (windowRun_sound nine166 (n:=109) (by decide +kernel)) l r

private theorem nine166Transfer12b1 (l r : Nat) :
    Reaches nine166 ⟨27,l,programWord 275582281580543 r⟩ (faceLeft 0 l (programWord 275702540664831 r)) :=
  packed_reaches (.inside 27 0 0 49 275582281580543) (.pastLeft 0 49 275702540664831)
    (a:=windowAt 27 0 49 275582281580543) (b:=windowAt 0 (-1) 49 275702540664831) (by decide +kernel) (by decide +kernel)
    (windowRun_sound nine166 (n:=131) (by decide +kernel)) l r

private theorem nine166Transfer13b0 (l r : Nat) :
    Reaches nine166 ⟨26,l,programWord 275599461449727 r⟩ (faceLeft 20 l (programWord 275582281580543 r)) :=
  packed_reaches (.inside 26 0 0 49 275599461449727) (.pastLeft 20 49 275582281580543)
    (a:=windowAt 26 0 49 275599461449727) (b:=windowAt 20 (-1) 49 275582281580543) (by decide +kernel) (by decide +kernel)
    (windowRun_sound nine166 (n:=113) (by decide +kernel)) l r

theorem nine166_implements : Implements nine166 := by
  intro top cache stack carry param tail pad s
  obtain ⟨pc,left,out,stream⟩ := s
  match pc with
  | 8 =>
    cases stream with
    | zero =>
      have op := nine166_zeroDecrement [] [top,out,cache,left,stack,carry,param] (by change 0 < 8; decide) pad (programWord 275702540664831 tail)
      exact ⟨pad,op.trans (nine166Transfer8b1 _ tail)⟩
    | succ v =>
      have op := nine166_positiveDecrement [] [top,out,cache,left,stack,carry,param] (by change 0 < 8; decide) pad v (137851270332415+281474976710656*tail)
      have word : 2*(137851270332415+281474976710656*tail)+1 = programWord 275702540664831 tail := by unfold programWord; omega
      rw [word] at op
      exact ⟨pad+1,op.trans (nine166Transfer8b0 _ tail)⟩
  | 9 =>
    have op := nine166_increment [stream,top] [cache,left,stack,carry,param] (by change 2 < 8; decide) pad out (137816910594047+281474976710656*tail)
    have word : 2*(137816910594047+281474976710656*tail)+1 = programWord 275633821188095 tail := by unfold programWord; omega
    rw [word] at op
    exact ⟨pad+1,op.trans (nine166Transfer9b0 _ tail)⟩
  | 10 =>
    cases left with
    | zero =>
      have op := nine166_zeroDecrement [stream,top,out,cache] [stack,carry,param] (by change 4 < 8; decide) pad (programWord 275616641318911 tail)
      exact ⟨pad,op.trans (nine166Transfer10b1 _ tail)⟩
    | succ v =>
      have op := nine166_positiveDecrement [stream,top,out,cache] [stack,carry,param] (by change 4 < 8; decide) pad v (137808320659455+281474976710656*tail)
      have word : 2*(137808320659455+281474976710656*tail)+1 = programWord 275616641318911 tail := by unfold programWord; omega
      rw [word] at op
      exact ⟨pad+1,op.trans (nine166Transfer10b0 _ tail)⟩
  | 12 =>
    cases out with
    | zero =>
      have op := nine166_zeroDecrement [stream,top] [cache,left,stack,carry,param] (by change 2 < 8; decide) pad (programWord 275582281580543 tail)
      exact ⟨pad,op.trans (nine166Transfer12b1 _ tail)⟩
    | succ v =>
      have op := nine166_positiveDecrement [stream,top] [cache,left,stack,carry,param] (by change 2 < 8; decide) pad v (137791140790271+281474976710656*tail)
      have word : 2*(137791140790271+281474976710656*tail)+1 = programWord 275582281580543 tail := by unfold programWord; omega
      rw [word] at op
      exact ⟨pad+1,op.trans (nine166Transfer12b0 _ tail)⟩
  | 13 =>
    have op := nine166_increment [stream,top,out,cache] [stack,carry,param] (by change 4 < 8; decide) pad left (137799730724863+281474976710656*tail)
    have word : 2*(137799730724863+281474976710656*tail)+1 = programWord 275599461449727 tail := by unfold programWord; omega
    rw [word] at op
    exact ⟨pad+1,op.trans (nine166Transfer13b0 _ tail)⟩
  | 15 =>
    cases out with
    | zero =>
      have op := nine166_zeroDecrement [stream,top] [cache,left,stack,carry,param] (by change 2 < 8; decide) pad (programWord 275152784850943 tail)
      exact ⟨pad,op.trans (nine166Transfer15b1 _ tail)⟩
    | succ v =>
      have op := nine166_positiveDecrement [stream,top] [cache,left,stack,carry,param] (by change 2 < 8; decide) pad v (137576392425471+281474976710656*tail)
      have word : 2*(137576392425471+281474976710656*tail)+1 = programWord 275152784850943 tail := by unfold programWord; omega
      rw [word] at op
      exact ⟨pad+1,op.trans (nine166Transfer15b0 _ tail)⟩
  | 16 =>
    have op := nine166_increment [] [top,out,cache,left,stack,carry,param] (by change 0 < 8; decide) pad stream (137713831378943+281474976710656*tail)
    have word : 2*(137713831378943+281474976710656*tail)+1 = programWord 275427662757887 tail := by unfold programWord; omega
    rw [word] at op
    exact ⟨pad+1,op.trans (nine166Transfer16b0 _ tail)⟩
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 11 | 14 | _+17 => exact ⟨pad,.refl _ _⟩

/-- On any supplied finite tape, the actual binary table decodes the first
Cantor pair, with no bound on the proof number or either field. -/
theorem nine166_reads_first_field (a b k : Nat) :
    ∃ p, Reaches nine166 (proofInput (NF192.Numerical.pair a b) k)
      (atSource 0 0 0 0 0 (returnBlocks k) p ⟨17,a,0,b⟩) := by
  rw [proofInput_is_frame]
  exact lifts nine166 nine166_implements (FieldReader.reads_field a b) 0 0 0 0 0 (returnBlocks k) 0

#print axioms nine166_reads_first_field

end NFCS.Binary.Reader
