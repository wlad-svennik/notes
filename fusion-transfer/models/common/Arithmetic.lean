import Iteration

/- Arithmetic inside a point world. The construction uses definable
   induction only, including for the functionality of the iteration graph. -/
namespace Internal.Numbers
open World Iteration Classical
noncomputable section
variable {P : Type} [World P]
set_option maxHeartbeats 3000000

def mark : P := (other (r (p : P))).choose
def S (x : P) := pair x mark
theorem ms : Map (S (P:=P)) := join input (const _)
theorem nz (x : P) : S x ≠ p := by
  intro h
  exact (other (r (p : P))).choose_spec ((right x mark).symm.trans (congrArg r h))
theorem cancel {x y : P} (e : S x = S y) : x=y := (inj e).1

variable [Iteration P]
def N (x : P) := reach S p x
theorem tn : Test (N (P:=P)) :=
  uniform (g:=fun _ => S) (comp ms projR) (const p) input
theorem zero : N (p : P) := start ms _
theorem succ {x : P} (h : N x) : N (S x) := step ms p _ h
theorem ind {A : P → Prop} (t : Test A) (z : A p)
    (c : ∀ x, N x → A x → A (S x)) (x) (hx : N x) : A x :=
  (least ms (tand tn t) p ⟨zero,z⟩ (fun y i => ⟨succ i.1,c y i.1 i.2⟩) _ hx).2

/-- Every point of an orbit is either the start or an actual next point.
    Only minimality for one definable predicate is used. -/
theorem casesReach {F : P → P} (m : Map F) (a z) (h : reach F a z) :
    z=a ∨ ∃ w, reach F a w ∧ F w = z := by
  have t : Test (reach F a) := uniform (g:=fun _ => F) (comp m projR) (const _) input
  have u : Test (fun y => y=a ∨ ∃ w, reach F a w ∧ F w = y) := by
    apply tor (teq input (const a))
    apply tex
    exact tand (via t projR) (teq (comp m projR) projL)
  refine least m u a (.inl rfl) ?_ z h
  rintro y (rfl|⟨w,i,rfl⟩)
  · exact .inr ⟨_,start m _,rfl⟩
  · exact .inr ⟨_,step m _ _ i,rfl⟩

/-- A parameter-dependent recursion has a single represented operation.
    The selection function is unconstrained off the number domain. -/
theorem recursion {a : P → P} {g : P → P → P} (ma : Map a)
    (mg : Map (fun z => g (l z) (r z))) (ha : ∀ u, N u → N (a u))
    (hg : ∀ u, N u → ∀ y, N y → N (g u y)) :
    ∃ f : P → P → P, Map (fun z => f (l z) (r z)) ∧
      ∀ u, N u → f u p = a u ∧ ∀ x, N x → N (f u x) ∧ f u (S x) = g u (f u x) := by
  let F (u z : P) := pair (S (l z)) (g u (r z))
  let base (u : P) := pair p (a u)
  let L (u : P) := reach (F u) (base u)
  let A (t y : P) := L (l t) (pair (r t) y)
  have t : Test (fun z => A (l z) (r z)) := by
    unfold A L
    apply uniform (g:=fun z => F (l (l z)))
    · exact join (comp ms (ml projR)) (binaryMap (g:=g) mg (ml (ml projL)) (mr projR))
    · exact join (const _) (comp ma (ml projL))
    · exact join (mr projL) projR
  obtain ⟨h,mh,sel⟩ := select (A:=A) t
  let f (u x : P) := h (pair u x)
  refine ⟨f,comp mh (join projL projR),?_⟩
  intro u nu
  have m : Map (F u) := join (comp ms projL) (binaryMap (g:=g) mg (const _) projR)
  have b : L u (base u) := start m _
  have chooseVal (x y) (i : L u (pair x y)) : L u (pair x (f u x)) := by
    have w : A (pair u x) y := by simpa only [A,left,right]
    simpa only [A,left,right,f] using sel (pair u x) ⟨y,w⟩
  let Good (x : P) := N (f u x) ∧ L u (pair x (f u x)) ∧
    ∀ z, L u z → l z = x → r z = f u x
  have tl : Test (L u) := uniform (g:=fun _ => F u) (comp m projR) (const _) input
  have mf : Map (f u) := comp mh (join (const _) input)
  have test : Test Good := by
    apply tand (via tn mf)
    apply tand (via tl (join input mf))
    apply tall
    exact timp (via tl projR) (timp (teq (ml projR) projL) (teq (mr projR) (comp mf projL)))
  have atZero (z) (i : L u z) (e : l z=p) : r z=a u := by
    rcases casesReach m _ _ i with rfl|⟨w,_,rfl⟩
    · exact right _ _
    · exact (nz _ ((left _ _).symm.trans e)).elim
  have b₀ := chooseVal p (a u) b
  have e₀ : f u p = a u := (right _ _).symm.trans (atZero _ b₀ (left _ _))
  have init : Good p := ⟨e₀.symm ▸ ha u nu,b₀,fun z i j => (atZero z i j).trans e₀.symm⟩
  have next (x) (ok : Good x) : Good (S x) ∧ f u (S x) = g u (f u x) := by
    have cv (z) (i : L u z) (e : l z=S x) : r z=g u (f u x) := by
      rcases casesReach m _ _ i with rfl|⟨w,j,rfl⟩
      · exact (nz _ (e.symm.trans (left _ _))).elim
      · have d : S (l w) = S x := (left _ _).symm.trans e
        exact (right _ _).trans (congrArg (g u) (ok.2.2 w j (cancel d)))
    have nxt := step m _ _ ok.2.1
    have i : L u (pair (S x) (g u (f u x))) := by
      simpa only [F,left,right] using nxt
    have j := chooseVal _ _ i
    have e : f u (S x) = g u (f u x) := (right _ _).symm.trans (cv _ j (left _ _))
    exact ⟨⟨e.symm ▸ hg u nu _ ok.1,j,fun z k l => (cv z k l).trans e.symm⟩,e⟩
  refine ⟨e₀,fun x hx => ?_⟩
  have ok := ind test init (fun y _ w => (next y w).1) x hx
  exact ⟨ok.1,(next x ok).2⟩

structure Ops (P : Type) [World P] [Iteration P] where
  add : P → P → P
  mul : P → P → P
  ma : Map (fun z => add (l z) (r z))
  mm : Map (fun z => mul (l z) (r z))
  plus : ∀ u, N u → add u p = u ∧ ∀ x, N x → N (add u x) ∧ add u (S x) = S (add u x)
  times : ∀ u, N u → mul u p = p ∧ ∀ x, N x → N (mul u x) ∧ mul u (S x) = add (mul u x) u

theorem ops : Nonempty (Ops P) := by
  obtain ⟨add,ma,h⟩ := recursion (g:=fun _ => S) input (comp ms projR)
    (fun _ i => i) (fun _ _ _ i => succ i) (P:=P)
  obtain ⟨mul,mm,j⟩ := recursion (g:=fun x y => add y x) (const p)
    (binaryMap (g:=add) ma projR projL) (fun _ _ => zero) (fun x i y j => ((h y j).2 x i).1)
  exact ⟨⟨add,mul,ma,mm,h,j⟩⟩
end
end Internal.Numbers
#print axioms Internal.Numbers.ops
