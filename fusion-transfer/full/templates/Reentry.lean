import Move
namespace Micro
open Loc

/-- A failed C test drains B by returning to the same C test.
The entry increment is cancelled by the first test of T. -/
def ReentryAt (a : Code) (p rank exit : Nat) : Prop :=
    a p = .dn T (p+1) (p+6) ∧
    a (p+1) = .dn C p (p+2) ∧
    a (p+2) = .dn B (p+1) p ∧
    a (p+3) = .up T p ∧
    a (p+5) = .dn C rank exit ∧
    Mov a (p+6) B T (p+5)

-- The first pass can leave a positive surplus k in C. A transfer on a
-- failed cache test consumes B permanently.
theorem first_pass {a : Code} {p rank exit : Nat} (h : ReentryAt a p rank exit)
    (b c s w t : Nat) :
    ∃ k v, Steps a (p+1) ⟨b,c,0,s,w,0,0,t⟩ (p+5) ⟨0,k,0,s,w,0,0,v⟩ ∧
      k ≤ c+b ∧ (if k=0 then v else 0) = if c=t+1 then b else 0 := by
  obtain ⟨testT,testC,extra,_,_,output⟩ := h
  have emit (u v : Nat) :
      Steps a (p+6) ⟨u,v,0,s,w,0,0,0⟩ (p+5) ⟨0,v,0,s,w,0,0,u⟩ := by
    simpa [add,get,put] using output.run (by decide) ⟨u,v,0,s,w,0,0,0⟩
  have spent (u v j : Nat) (test : a j = .dn T (p+1) (p+6)) :
      ∃ k, Steps a j ⟨0,v,0,s,w,0,0,u⟩ (p+5) ⟨0,k,0,s,w,0,0,0⟩ ∧ k ≤ v := by
    induction u generalizing v j with
    | zero => exact ⟨v,.trans (.no test rfl) (emit 0 v),Nat.le_refl _⟩
    | succ u ih =>
      cases v with
      | zero =>
        obtain ⟨k,f,g⟩ := ih 0 p testT
        exact ⟨k,.trans (.yes test (k:=u) rfl)
          (.trans (.no testC rfl) (.trans (.no extra rfl) f)),g⟩
      | succ v =>
        obtain ⟨k,f,g⟩ := ih v p testT
        exact ⟨k,.trans (.yes test (k:=u) rfl) (.trans (.yes testC (k:=v) rfl) f),by omega⟩
  have low (u : Nat) :
      ∃ k, Steps a (p+1) ⟨b,0,0,s,w,0,0,u⟩ (p+5) ⟨0,k,0,s,w,0,0,0⟩ ∧ k ≤ b := by
    have drain (x : Nat) : Steps a (p+1) ⟨x,0,0,s,w,0,0,u⟩ p ⟨0,0,0,s,w,0,0,u⟩ := by
      induction x with
      | zero => exact .trans (.no testC rfl) (.no extra rfl)
      | succ x ih =>
        exact .trans (.no testC rfl) (.trans (.yes extra (k:=x) rfl) ih)
    obtain ⟨k,f,g⟩ := spent u 0 p testT
    exact ⟨k,(drain b).trans f,by omega⟩
  induction t generalizing c with
  | zero =>
    cases c with
    | zero =>
      obtain ⟨k,f,g⟩ := low 0
      exact ⟨k,0,f,by omega,by simp⟩
    | succ c =>
      exact ⟨c,b,.trans (.yes testC (k:=c) rfl) (.trans (.no testT rfl) (emit b c)),
        by omega,by simp⟩
  | succ t ih =>
    cases c with
    | zero =>
      obtain ⟨k,f,g⟩ := low (t+1)
      exact ⟨k,0,f,by omega,by simp⟩
    | succ c =>
      obtain ⟨k,v,f,g,e⟩ := ih c
      exact ⟨k,v,.trans (.yes testC (k:=c) rfl) (.trans (.yes testT (k:=t) rfl) f),
        by omega,by simpa only [Nat.succ.injEq] using e⟩

/-- On re-entry B is zero. Rank dispatch and its actuator can compute any
    new comparison operand and need only keep B zero and leave C fixed.
    The descent argument is on C, independently of the growth of T. -/
theorem reentry_compare {a : Code} {p rank exit : Nat} (h : ReentryAt a p rank exit)
    (retry : ∀ c s w t, ∃ u,
        Steps a rank ⟨0,c,0,s,w,0,0,t⟩ (p+1) ⟨0,c,0,s,w,0,0,u⟩)
    (b c s w t : Nat) :
    Steps a (p+1) ⟨b,c,0,s,w,0,0,t⟩ exit
      ⟨0,0,0,s,w,0,0,if c=t+1 then b else 0⟩ := by
  have check := h.2.2.2.2.1
  have zero (c t : Nat) :
      Steps a rank ⟨0,c,0,s,w,0,0,t⟩ exit ⟨0,0,0,s,w,0,0,0⟩ := by
    induction c using Nat.strongRecOn generalizing t with
    | ind c ih =>
      obtain ⟨u,r⟩ := retry c s w t
      obtain ⟨k,v,f,g,e⟩ := first_pass h 0 c s w u
      apply (r.trans f).trans
      cases k with
      | zero =>
        simp only [ite_self,ite_true] at e
        subst v
        exact .no check rfl
      | succ k =>
        exact .trans (.yes check (k:=k) rfl) (ih k (by omega) v)
  obtain ⟨k,v,f,_,e⟩ := first_pass h b c s w t
  rw [←e]
  apply f.trans
  cases k with
  | zero => exact .no check rfl
  | succ k => exact .trans (.yes check (k:=k) rfl) (zero k v)

#print axioms first_pass
#print axioms reentry_compare

def Reentry (a : Code) : Prop := ReentryAt a @@PC77@@ 27 @@PC69@@

theorem reenter {a : Code} (shape : Reentry a)
    (retry : ∀ c s w t, Steps a 27 ⟨0,c,0,s,w,0,0,t⟩ @@PC76@@ ⟨0,c,0,s,w,0,0,CountUp.I t 0⟩)
    (b c s w t : Nat) :
    Steps a @@PC76@@ ⟨b,c,0,s,w,0,0,t⟩ @@PC69@@ ⟨0,0,0,s,w,0,0,if c=t+1 then b else 0⟩ :=
  reentry_compare (p:=@@PC77@@) (rank:=27) (exit:=@@PC69@@) shape
    (fun c s w t => ⟨_,retry c s w t⟩) b c s w t

#print axioms reenter
end Micro
