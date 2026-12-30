import Short
namespace Unary
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- The success scanner passes individual separators between unary blocks.
theorem pass_one (l r : Bits) : Go (rt 25 l (z (i r))) (rt 25 (i (z l)) r) := by
  apply go 2
  simp only [run,a25_0,a28_1]

theorem pass_block (v : Nat) (l r : Bits) :
    Go (rt 25 l (flipBlock v r)) (rt 25 (block v l) r) := by
  unfold flipBlock block
  rw [rep,rep,← rep_snoc v (z l)]
  exact (pass_one _ _).trans (right a25_1 v _ _)

-- The double separator takes nine steps, including the first padding one.
theorem pass_two (l r : Bits) :
    Go (rt 25 l (z (z (i r)))) (rt 25 (i (z (z l))) r) := by
  apply go 9
  simp only [run,a25_0,a28_0,a29_0,a30_0,a29_1,a31_0,a45_0,a28_1,lt_z]

-- The terminal zero of S is replaced by the new W block. A positive S
-- supplies a one to turn into its own replacement zero separator.
theorem create_tail (r : Bits) :
    Go (rt 3 [] (z (z (i r)))) (rt 25 (i (z [])) (z r)) := by
  apply go 4
  simp only [run,a3_0,a26_0,a27_1,lt_i,a25_1]

theorem create_base (s : Nat) (r : Bits) :
    Go (lt (atSlot false 1) (file [s+1]) r)
       (rt 25 (file [s,0]) r) := by
  refine (left (selector_scan false 0 (by decide)) (s+2) (z []) r).trans ?_
  refine (one_zero false 0 (by decide) [] _).trans ?_
  refine (create_tail (rep (s+1) r)).trans ?_
  exact pass_block s (i (z [])) r

theorem create_route (ps : List Nat) (h : ps.length < 7) (s : Nat) (r : Bits) :
    Go (lt (atSlot false (ps.length+1)) (file (ps ++ [s+1])) r)
       (rt 25 (file (ps ++ [s,0])) r) := by
  induction ps generalizing r with
  | nil => exact create_base s r
  | cons w ps ih =>
    rw [List.length_cons] at h
    have hl : ps.length+1 < 9 := by omega
    rw [List.length_cons,atSlot,List.cons_append,file,block,List.cons_append,file]
    refine (left (selector_scan false (ps.length+1) hl) (w+1) _ _).trans ?_
    refine (one_zero false (ps.length+1) hl _ _).trans ?_
    exact (ih (by omega) (flipBlock w r)).trans (pass_block _ _ _)

theorem create_engine (ps : List Nat) (h : ps.length < 7) (s p : Nat) (r : Bits) :
    Prog (lt (selector false (ps.length+1)) (stored (ps ++ [s+1]) (p+1)) (i r))
         (rt 25 (stored (ps ++ [s,0]) (p+1)) (i r)) := by
  apply Go.strict _ (by change 16 + (ps.length+1+1) ≠ 25; omega)
  have sc : ScanL (selector false (ps.length+1)) := selector_scan false _ (by omega)
  unfold stored
  refine (left sc (p+1) _ _).trans ?_
  refine (enter false (ps.length+1) (by omega) _ _).trans ?_
  refine (create_route ps h s _).trans ?_
  refine (pass_two _ (rep p (i r))).trans ?_
  have q := right a25_1 p (i (fixed (ps ++ [s,0]))) (i r)
  rw [rep_snoc p (fixed _)] at q
  exact q
#print axioms create_engine
end Unary

namespace Wall
open Unary
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem install (v : Regs) (hs : 0 < v 6) (hw : v 7 = 0) (p : Nat) (r : Bits) :
    Prog (lt 24 (stored (shortList v) (p+1)) (i r))
         (rt 25 (stored (fileList (upd v 6 false)) (p+1)) (i r)) := by
  let ps := [v 0,v 1,v 2,v 3,v 4,v 5]
  let s := v 6 - 1
  have eq : v 6 = s+1 := by unfold s; omega
  have inp : shortList v = ps ++ [s+1] := by rw [← eq]; rfl
  have out : fileList (upd v 6 false) = ps ++ [s,0] := by
    rw [← hw]
    rfl
  rw [inp,out]
  exact create_engine ps (by simp [ps]) s p r
#print axioms install
end Wall
