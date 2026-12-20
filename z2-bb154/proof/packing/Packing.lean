import Std

/- This is a separate finite optimization problem. The two trees, the relay
   test and the rule of at most one slot per side per state are fixed. -/
namespace Packing154
set_option maxRecDepth 16000
set_option maxHeartbeats 28000000

-- Leaf indices 0 through 5 are A, B, C, Z, *, +. Missing children use 80.
-- C has an extra virtual Z edge on 1 for the relay test.
def children : Array (Nat × Nat) := #[(80, 80),(80, 80),(3, 80),(80, 80),(80, 80),(80, 80),(1, 5),(2, 6),(4, 5),(3, 8),(9, 4),(7, 10),(2, 4),(1, 12),(11, 13),(2, 8),(1, 4),(3, 5),(16, 17),(15, 18),(4, 13),(4, 20),(21, 5),(22, 17),(3, 4),(8, 24),(25, 12),(2, 17),(26, 27),(28, 0),(29, 23),(3, 0),(4, 31),(30, 32),(25, 4),(2, 0),(35, 4),(34, 36),(5, 37),(25, 38),(1, 15),(39, 40),(1, 0),(42, 20),(43, 38),(25, 44),(43, 8),(45, 46),(47, 8),(41, 48),(33, 49),(23, 50),(51, 46),(19, 52),(53, 42),(9, 54),(14, 55),(21, 0),(57, 4),(15, 58),(1, 36),(57, 0),(60, 61),(59, 62),(56, 63),(34, 8),(40, 65),(66, 31),(19, 5),(4, 38),(1, 31),(70, 22),(69, 71),(11, 72),(4, 8),(73, 74),(68, 75),(67, 76),(64, 77),(3, 15)]
def root : Nat := 78
def header : Nat := 79
def left : List Nat := [7,8,9,11,14,15,16,19,21,22,23,25,26,28,29,30,33,34,35,39,40,41,42,43,45,47,51,53,56,57,59,60,64,66,67,68,69,70,73,79]
def right : List Nat := [6,8,10,12,13,15,17,18,20,22,23,24,27,31,32,36,37,38,40,42,44,46,48,49,50,52,54,55,58,61,62,63,65,71,72,74,75,76,77,78]
def packing : List (Nat × Nat) := [(68, 6),(8, 8),(9, 24),(34, 12),(26, 13),(14, 20),(15, 15),(16, 58),(21, 17),(22, 22),(23, 23),(35, 27),(57, 31),(70, 32),(60, 37),(39, 44),(40, 40),(42, 42),(79, 74)]
def closedPairs : List (Nat × Nat) := [(23, 23),(39, 44),(26, 13),(34, 6),(34, 12),(68, 6),(14, 20),(22, 22),(57, 31),(21, 17),(8, 8),(60, 37),(40, 40),(70, 32),(16, 58),(16, 6),(42, 42),(42, 31),(15, 15),(35, 61),(35, 27),(9, 74),(9, 24),(79, 74),(79, 40)]
def cover : List Nat := [68,8,9,34,26,14,15,16,21,22,23,35,57,70,60,39,40,42,79]

def forks := (List.range 74).map (· + 6)
def kids (i : Nat) := children[i]?.getD (80,80)
def l (i : Nat) := (kids i).1
def r (i : Nat) := (kids i).2
def render : Nat → Nat → List Char
 | 0, _ => ['?']
 | n+1, q =>
    if q < 6 then [("ABCZ*+".toList[q]?).getD '?']
    else '(' :: (render n (l q) ++ render n (r q) ++ [')'])

def rowChars : List (List Char) := [['C','B','+','Z','*','+','*','B','C','*','Z','*','+','C','*','+','B','*','Z','+','*','*'],
  ['B','C','*','+','Z','+','*','+','Z','*','C','*'],
  ['C','Z','+','A','*','*','B','C','*','+','Z','+','*','Z','A','*','+','Z','*','+','*','+','Z','*','*'],
  ['C','A','*','B','C','*','+','*','+','Z','*','B','A','*','B','C','*','+','*','+','Z','*','*'],
  ['C','A','*','B','A','*','B','C','*','*','+','*','+'],
  ['B','A','*','B','C','*','*','+','B','A','C','*','+','*','*'],
  ['B','C','*','A','*','B','C','A','*','*','*'],
  ['B','C','*','A','A','B','C','*','+','*','+','Z','*','*','*','+'],
  ['Z','A','C','*','+','B','*','Z','+','+','C','B','+','Z','*','+','*','*','+','*','+','Z','*','*'],
  ['C','A','*','B','Z','A','*','*','B','C','*','+','*','*','+']]

def order : List Char := ['0','.','0',',','1','.','0',',','2','.','0',',','3','.','0',',','4','.','0',',','5','.','0',',','6','.','0',',','7','.','0',',','8','.','0',',','9','.','0',',',' ']
def wiring : List Char := [' ','6','1',' ','6','5',' ','6','6',' ','9',' ','1','5',' ','5','6',' ','2',' ','5',' ','4',' ','-','4','7',' ','3',' ','4',' ','8',' ','9',' ','6',' ','2','0',' ','-','6','2',' ','7',' ','2',' ','4',' ','-','5','0',' ','1','6',' ','1','3',' ','1','4',' ','1','2',' ','-','3','5',' ','-','1','9',' ','5',' ','1','6',' ','1','6',' ','1','7',' ','8',' ','7',' ','2','5',' ','-','3','1',' ','2','6',' ','2','0',' ','0',' ','2','1',' ','1','8',' ','2','2',' ','5','8',' ','2','3',' ','4',' ','-','2','1',' ','-','2','3',' ','2',' ','4',' ','2','6',' ','4','8',' ','5',' ','2','8',' ','-','3','6',' ','1','2',' ','1',' ','3','0',' ','2','9',' ','0',' ','1',' ','1','1',' ','3','2',' ','2','9',' ','1','9',' ','7',' ','3','3',' ','3','5',' ','3','4',' ','7',' ','3','6',' ','3','7',' ','3','1',' ','3','8',' ','2','4',' ','3','9',' ','1','8',' ','3','5',' ','4','0',' ','4','1',' ','1','5',' ','3','2',' ','4','2',' ','4','3',' ','8',' ','4','4',' ','1','1',' ','0',' ','-','1','8',' ','1','3',' ','1','2',' ','2','7',' ','-','5','4',' ','0',' ','4','6',' ','4','9',' ','4','8',' ','5','0',' ','4','7',' ','5','1',' ','4','5',' ','7',' ','2','5',' ','5','3',' ','3','0',' ','4','6',' ','5','4',' ','5',' ','-','4','3',' ','2','8',' ','4',' ','4','6',' ','-','3','3',' ','1','7',' ','5','8',' ','5','9',' ','5','7',' ','6','0',' ','1','0',' ','6','6',' ','6','1',' ','6','2',' ','5','6',' ','6','3',' ','5','5',' ','6','4',' ','5','2',' ','-','5','4',' ','-','1','2','\n']

theorem exact_tree :
    String.ofList (order ++ render 24 root ++ wiring) =
      (include_str "../decoder/selected.layout") ∧
    String.ofList (render 24 header) = "(Z(C(*+)))" ∧
    ((render 24 root).filter fun c => c != '(' && c != ')') = rowChars.flatten ∧
    String.ofList (rowChars.flatMap fun row => row ++ ['\n']) =
      (include_str "../source/word.txt") := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- The strict index bound and unique ordered children give a DAG in
-- postorder. Checking the rendered roots rules out truncation.
theorem shape :
    children.size = 80 ∧ (forks.map kids).Nodup ∧
    (forks.all fun q => l q < q && r q < q) = true ∧
    (forks.all fun q => q == root || q == header ||
      forks.any fun p => l p == q || r p == q) = true := by
  decide +kernel

def slots (f : Nat → Nat) (start : Nat) :=
  forks.filter fun x => x == start || forks.any fun y => f y == x

theorem entries :
    slots l header = left ∧ slots r root = right ∧
    left.length = 40 ∧ right.length = 40 := by decide +kernel

abbrev Edge := Nat × Nat

def route (f : Nat → Nat) (x y a b : Nat) :=
  a != x && b != y && f a == f x && f b == f y

def via (es : List Edge) (f : Nat → Nat) (x y : Nat) : Bool :=
  f x == f y ||
    forks.any (fun i => route f x y (l i) (r i)) ||
    es.any (fun p => route f x y (l p.1) (r p.2) || route f x y (l p.2) (r p.1))

def allowed (es : List Edge) (x y : Nat) : Bool := via es l x y && via es r x y

/-- A relay may use any finite list of previously justified shares.
    No bound is imposed on the number of levels. -/
inductive Share : Edge → Prop
  | step (x y) (hx : x ∈ left) (hy : y ∈ right)
      (es : List Edge) (prev : ∀ e ∈ es, Share e)
      (ok : allowed es x y = true) : Share (x,y)

theorem via_mono {es : List Edge} {f x y}
    (h : ∀ e ∈ es, e ∈ closedPairs) (ok : via es f x y = true) :
    via closedPairs f x y = true := by
  simp only [via,Bool.or_eq_true,List.any_eq_true] at ok ⊢
  rcases ok with a|⟨e,p,g⟩
  · exact Or.inl a
  · exact Or.inr ⟨e,h _ p,g⟩

-- Split the finite closure check so the kernel can release intermediate
-- reductions between batches, including during leanchecker replay.
private def rowOK (x : Nat) := right.all fun y =>
  closedPairs.contains (x,y) || !allowed closedPairs x y

private theorem joinRows {a b : List Nat} (ha : a.all rowOK = true)
    (hb : b.all rowOK = true) : (a ++ b).all rowOK = true := by
  rw [List.all_append, ha, hb]
  rfl

private theorem block0 : ([7, 8, 9, 11] : List Nat).all rowOK = true := by
  decide +kernel
private theorem block1 : ([14, 15, 16, 19] : List Nat).all rowOK = true := by
  decide +kernel
private theorem block2 : ([21, 22, 23, 25] : List Nat).all rowOK = true := by
  decide +kernel
private theorem block3 : ([26, 28, 29, 30] : List Nat).all rowOK = true := by
  decide +kernel
private theorem block4 : ([33, 34, 35, 39] : List Nat).all rowOK = true := by
  decide +kernel
private theorem block5 : ([40, 41, 42, 43] : List Nat).all rowOK = true := by
  decide +kernel
private theorem block6 : ([45, 47, 51, 53] : List Nat).all rowOK = true := by
  decide +kernel
private theorem block7 : ([56, 57, 59, 60] : List Nat).all rowOK = true := by
  decide +kernel
private theorem block8 : ([64, 66, 67, 68] : List Nat).all rowOK = true := by
  decide +kernel
private theorem block9 : ([69, 70, 73, 79] : List Nat).all rowOK = true := by
  decide +kernel

theorem closed :
    (left.all fun x => right.all fun y =>
      closedPairs.contains (x,y) || !allowed closedPairs x y) = true :=
  joinRows block0
    (joinRows block1
    (joinRows block2
    (joinRows block3
    (joinRows block4
    (joinRows block5
    (joinRows block6
    (joinRows block7
    (joinRows block8
    block9))))))))

theorem contained {e} (h : Share e) : e ∈ closedPairs := by
  induction h with
  | step x y hx hy es _ ok ih =>
    have k := List.all_eq_true.mp (List.all_eq_true.mp closed x hx) y hy
    have v := Bool.and_eq_true_iff.mp ok
    have a : allowed closedPairs x y = true :=
      Bool.and_eq_true_iff.mpr ⟨via_mono ih v.1,via_mono ih v.2⟩
    simpa only [a,Bool.not_true,Bool.or_false,List.contains_iff_mem] using k

theorem covering :
    (closedPairs.all fun e => cover.contains e.1) = true ∧
    closedPairs.length = 25 ∧ cover.length = 19 := by decide +kernel

def Valid (m : List Edge) : Prop :=
  (m.map Prod.fst).Nodup ∧ (m.map Prod.snd).Nodup ∧ ∀ e ∈ m, Share e

theorem size_of_subset {xs ys : List Nat} (h : xs.Nodup)
    (p : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp h
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (p x List.mem_cons_self)
    have v : xs.length ≤ (a ++ b).length := by
      apply ih hn
      intro y hy
      have k := p y (List.mem_cons_of_mem x hy)
      simp only [List.mem_append, List.mem_cons] at k ⊢
      rcases k with g | rfl | g
      · exact .inl g
      · exact (hx hy).elim
      · exact .inr g
    simpa only [List.length_append,List.length_cons,Nat.add_succ] using Nat.succ_le_succ v

theorem limit {m} (h : Valid m) : m.length ≤ 19 := by
  have sub : ∀ x ∈ m.map Prod.fst, x ∈ cover := by
    intro x hx
    obtain ⟨⟨a,b⟩,he,rfl⟩ := List.mem_map.mp hx
    have k := List.all_eq_true.mp covering.1 _ (contained (h.2.2 _ he))
    exact List.contains_iff_mem.mp k
  have q := size_of_subset h.1 sub
  rw [List.length_map] at q
  exact q

def cost (m : List Edge) := left.length + right.length - m.length

theorem lower {m} (h : Valid m) : 61 ≤ cost m := by
  have z := limit h
  rw [cost,entries.2.2.1,entries.2.2.2]
  omega

theorem witness : Valid packing := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have check : (packing.all fun e =>
      (left.contains e.1 && right.contains e.2) && allowed [] e.1 e.2) = true := by
    decide +kernel
  intro e he
  have r := List.all_eq_true.mp check e he
  simp only [Bool.and_eq_true,List.contains_iff_mem] at r
  exact .step e.1 e.2 r.1.1 r.1.2 [] (by simp) r.2

theorem optimum : (∀ m, Valid m → 61 ≤ cost m) ∧
    (Valid packing ∧ cost packing = 61) :=
  ⟨fun _ h => lower h, witness, by decide +kernel⟩

#print axioms exact_tree
#print axioms shape
#print axioms optimum
end Packing154
