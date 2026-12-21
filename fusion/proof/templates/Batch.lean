import Ops
import Tiles
import Compare
import Port133

namespace Micro
open Loc
open CountUp (E F inst unpair unpair_pair)
open Gate42 (word)
open Port133 (execute)
set_option maxRecDepth 20000
set_option maxHeartbeats 80000000

-- Dense 27 opens the header once. Dense @@PC12@@ repeats only the word.
theorem full_word : fits ops7 @@PC12@@ 28 word = true := by decide +kernel
theorem checkR : ops7 @@PC12@@ = .dn R @@PC110@@ @@PC109@@ := by decide +kernel
theorem preC : ops7 @@PC110@@ = .up C 28 := by decide +kernel
theorem axTest : ops7 27 = .dn R @@PC55@@ @@PC109@@ := by decide +kernel

-- R has already been decremented on entry to the header.
set_option maxHeartbeats 400000
theorem blocks (c k : Nat) (v : F) :
    Steps ops7 @@PC110@@ (Buf k c v) @@PC109@@ (Buf 0 (c+k+1) (execute c v k)) := by
  have b (h k : Nat) (x : F) :
     Steps ops7 @@PC110@@ (Buf k h x) @@PC12@@ (Buf k (h+1) (word.foldl (inst k (h+1)) x)) :=
    .trans (.tick preC) (fits_ok full_word k (h+1) x)
  have again (k h : Nat) (x : F) : Steps ops7 @@PC12@@ (Buf (k+1) h x) @@PC110@@ (Buf k h x) :=
    .yes checkR (k:=k) rfl
  induction k generalizing c v with
  | zero => exact (b c 0 v).trans (.no checkR rfl)
  | succ k ih =>
    rw [execute,show c+(k+1)+1=c+1+k+1 by omega]
    let y := word.foldl (inst (k+1) (c+1)) v
    exact (b c (k+1) v).trans ((again k (c+1) y).trans (ih (c+1) y))

set_option maxHeartbeats 400000
theorem partial_header (k c s p w : Nat) :
    Steps ops7 @@PC45@@ (Buf k c ⟨0,s,p,w⟩) @@PC110@@ (Buf k c ⟨E 0 c,s,p,w⟩) := by
  have matchC : fits ops7 @@PC110@@ @@PC45@@ [.c,.s,.i] = true := by decide +kernel
  have m := fits_ok matchC k c ⟨0,s,p,w⟩
  simp only [List.foldl_cons,List.foldl_nil,inst,F.push,unpair_pair] at m
  exact m

theorem header (k c : Nat) (v : F) :
    Steps ops7 @@PC55@@ (Buf k c v) @@PC110@@ (Buf k c (Port133.header c v)) := by
  have z : Save ops7 @@PC55@@ @@PC45@@ := by decide +kernel
  exact (z.run k c v).trans (partial_header k c (CountUp.pair v.t v.l) v.p v.w)

theorem ax (c k : Nat) (v : F) :
    Steps ops7 27 (Buf (k+1) c v) @@PC109@@ (Buf 0 (c+k+1) (execute c (Port133.header c v) k)) :=
  .trans (.yes axTest (k:=k) rfl) ((header k c v).trans (blocks c k (Port133.header c v)))

theorem toMODE (c : Nat) (v : F) :
    Steps ops7 @@PC109@@ (Buf 0 c v) @@PC69@@ ⟨0,0,0,v.l,v.w,0,0,if c=E v.t v.p then v.p else 0⟩ := by
  have ld : Load ops7 @@PC109@@ B @@PC94@@ := by decide +kernel
  have st : Star ops7 @@PC94@@ @@PC76@@ := by decide +kernel
  have e := (ld.run 0 c v (.inr (.inl rfl))).trans (st.run 0 c _)
  simp only [inst,F.push,unpair_pair,Buf,get] at e
  exact e.trans (compare133 _ _ _ _ _)

#print axioms full_word
#print axioms blocks
#print axioms partial_header
#print axioms header
#print axioms ax
#print axioms toMODE
end Micro
