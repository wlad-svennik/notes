import Std

/- This is a separate finite optimization problem. The two trees, the relay
   test, and the pattern that eliminates a dedicated comparison are fixed. -/
namespace Packing159
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

-- Leaf indices 0 through 5 are A, B, C, Z, *, +. Missing children use 85.
-- C has an extra virtual Z edge on 1 for the relay test.
def children : Array (Nat × Nat) := #[(85, 85),(85, 85),(3, 85),(85, 85),(85, 85),(85, 85),(3, 5),(6, 4),(7, 0),(2, 8),(2, 4),(1, 10),(4, 11),(12, 5),(13, 8),(9, 14),(4, 5),(3, 16),(3, 4),(16, 18),(17, 19),(12, 0),(20, 21),(5, 19),(11, 23),(24, 0),(22, 25),(26, 4),(1, 0),(16, 28),(29, 12),(30, 23),(2, 0),(32, 4),(13, 0),(24, 34),(33, 35),(36, 4),(32, 5),(4, 4),(17, 39),(38, 40),(7, 41),(3, 42),(23, 18),(43, 44),(45, 33),(37, 46),(31, 47),(2, 16),(49, 0),(17, 50),(4, 42),(51, 52),(48, 53),(1, 4),(33, 28),(56, 4),(55, 57),(58, 16),(49, 39),(29, 60),(30, 61),(1, 33),(62, 63),(64, 21),(65, 4),(59, 66),(2, 67),(23, 10),(6, 69),(13, 70),(68, 71),(54, 72),(27, 73),(56, 16),(3, 10),(76, 39),(1, 77),(75, 78),(74, 79),(17, 80),(81, 16),(15, 82),(76, 5)]
def root : Nat := 83
def header : Nat := 84
def left : List Nat := [6,7,9,11,12,13,15,16,17,20,22,23,24,26,27,29,30,31,32,33,36,37,38,43,45,48,49,51,54,55,56,58,59,62,64,65,68,74,75,76,81,84]
def right : List Nat := [8,10,11,12,14,16,18,19,21,23,25,28,33,34,35,39,40,41,42,44,46,47,50,52,53,57,60,61,63,66,67,69,70,71,72,73,77,78,79,80,82,83]
def packing : List (Nat × Nat) := [(6, 60),(9, 14),(49, 10),(11, 11),(12, 12),(13, 21),(16, 16),(17, 18),(20, 39),(23, 23),(38, 25),(31, 28),(32, 34),(33, 33),(43, 52),(55, 63),(75, 57),(76, 69),(84, 77)]
def cover : List Nat := [6,9,49,11,12,13,16,17,20,23,38,31,32,33,43,55,75,76,84]

def forks := (List.range 79).map (· + 6)
def kids (i : Nat) := children[i]?.getD (85,85)
def l (i : Nat) := (kids i).1
def r (i : Nat) := (kids i).2
def render : Nat → Nat → List Char
 | 0, _ => ['?']
 | n+1, q =>
    if q < 6 then [("ABCZ*+".toList[q]?).getD '?']
    else '(' :: (render n (l q) ++ render n (r q) ++ [')'])

def rowChars : List (List Char) := [['C','Z','+','*','A','*','B','C','*','+','Z','+','*','A','Z','*','+','Z','*','+','*','+','Z','*','*'],
  ['B','C','*','A','B','C','*','+','*','+','Z','*','A','*','*','+'],
  ['B','A','*','B','C','*','+','*','+','Z','*','C','A','*','B','C','*','+','*','+','Z','*','*'],
  ['B','C','*','+','A','*','Z','Z','+','*','C','A','+','Z','*','+','*','*','+','*','+','Z','*','Z','*'],
  ['C','A','*','Z','*','+','C','*','+','A','*','Z','+','*','C','A','+','Z','*','+','*','*'],
  ['C','B','*','C','A','*','B','A','*','*','+','*','+'],
  ['B','A','*','B','C','*','*','+','B','A','C','*','+','*','*'],
  ['B','C','A','*','*','B','C','*','A','*','*'],
  ['B','C','*','+','Z','+','+','*','+','Z','*','C','*'],
  ['C','A','*','B','A','*','+','B','Z','C','*','*','*','*','+']]

def order : List Char := ['8','.','2',',','4','.','0',',','5','.','0',',','7','.','0',',','6','.','2',',','0','.','1',',','3','.','2',',','1','.','0',',','2','.','4',',','9','.','0',',',' ']
def wiring : List Char := [' ','6','6',' ','6','9',' ','7','0',' ','7',' ','-','1',' ','-','3','3',' ','-','4','3',' ','4',' ','6',' ','0',' ','7',' ','8',' ','-','5','9',' ','4','1',' ','1',' ','1','0',' ','4',' ','-','2','3',' ','1','1',' ','9',' ','9',' ','5',' ','4',' ','-','5','5',' ','3',' ','1','5',' ','1','4',' ','-','3','6',' ','-','6','8',' ','1','2',' ','1','7',' ','1','6',' ','5',' ','1','9',' ','1','0',' ','3','1',' ','1','8',' ','4',' ','2','1',' ','2','5',' ','1','4',' ','1','1',' ','2','3',' ','-','2','8',' ','-','5','2',' ','0',' ','-','5','9',' ','4',' ','2','6',' ','2','6',' ','2','0',' ','2','8',' ','2','7',' ','4',' ','2','9',' ','-','2','3',' ','-','2','9',' ','1','7',' ','1','5',' ','3','2',' ','3','1',' ','3','3',' ','7',' ','3','4',' ','-','3','2',' ','1','5',' ','1','9',' ','3','6',' ','3','5',' ','2','7',' ','3','7',' ','3','8',' ','3','0',' ','3','9',' ','2','5',' ','-','5','5',' ','2',' ','0',' ','4','1',' ','4','2',' ','1','5',' ','3','5',' ','4','3',' ','4','4',' ','4','0',' ','-','3','9',' ','1',' ','2','5',' ','2','7',' ','6','2',' ','4','6',' ','1','4',' ','4','8',' ','6',' ','2','3',' ','5','0',' ','2','4',' ','4','6',' ','5','1',' ','1','2',' ','5','2',' ','4',' ','5','3',' ','5','4',' ','4','9',' ','5','5',' ','2',' ','6','3',' ','6',' ','5','7',' ','1','2',' ','5','8',' ','5','6',' ','5','9',' ','4','5',' ','6','0',' ','2','2',' ','-','5','5',' ','4','7',' ','4','1',' ','-','3','7',' ','7','0',' ','1',' ','6','4',' ','6','2',' ','6','5',' ','6','1',' ','6','6',' ','1','5',' ','1','4',' ','6','7',' ','6','8',' ','1','3',' ','-','3','3',' ','6','3','\n']

theorem exact_tree :
    String.ofList (order ++ render 24 root ++ wiring) =
      (include_str "../decoder/selected.layout") ∧
    String.ofList (render 24 header) = "((Z(C*))+)" ∧
    ((render 24 root).filter fun c => c != '(' && c != ')') = rowChars.flatten ∧
    String.ofList (rowChars.flatMap fun row => row ++ ['\n']) =
      (include_str "../source/word.txt") := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- The strict index bound and unique ordered children give a DAG in
-- postorder. Checking the rendered roots rules out truncation.
theorem shape :
    children.size = 85 ∧ (forks.map kids).Nodup ∧
    (forks.all fun q => l q < q && r q < q) = true ∧
    (forks.all fun q => q == root || q == header ||
      forks.any fun p => l p == q || r p == q) = true := by
  decide +kernel

def slots (f : Nat → Nat) (start : Nat) :=
  forks.filter fun x => x == start || forks.any fun y => f y == x

theorem entries :
    slots l header = left ∧ slots r root = right ∧
    left.length = 42 ∧ right.length = 42 := by decide +kernel

def via (f : Nat → Nat) (x y : Nat) : Bool :=
  f x == f y || forks.any (fun i =>
    l i != x && r i != y && f (l i) == f x && f (r i) == f y)
def compatible (x y : Nat) : Bool := via l x y && via r x y
def direct (q : Nat) : Bool :=
  l (l q) == 4 && kids (l (r q)) == (1,4)
def extra := if forks.any direct then 0 else 1

theorem needs_comparison : extra = 1 := by decide +kernel

theorem covering :
    (left.all fun x => cover.contains x ||
      right.all fun y => !compatible x y) = true := by
  decide +kernel

abbrev Edge := Nat × Nat
def Valid (m : List Edge) : Prop :=
  (m.map Prod.fst).Nodup ∧ (m.map Prod.snd).Nodup ∧
    ∀ e ∈ m, e.1 ∈ left ∧ e.2 ∈ right ∧ compatible e.1 e.2 = true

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
    obtain ⟨u,v,w⟩ := h.2.2 _ he
    have k := List.all_eq_true.mp covering a u
    by_cases c : a ∈ cover
    · exact c
    · have nc : cover.contains a = false := by simp [c]
      rw [nc,Bool.false_or] at k
      have no := List.all_eq_true.mp k b v
      simp only [w,Bool.not_true] at no
      contradiction
  have q := size_of_subset h.1 sub
  rw [List.length_map] at q
  exact q

def cost (m : List Edge) := left.length + right.length - m.length + extra

theorem lower {m} (h : Valid m) : 66 ≤ cost m := by
  have z := limit h
  rw [cost,entries.2.2.1,entries.2.2.2,needs_comparison]
  omega

theorem witness : Valid packing := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have check : (packing.all fun e =>
      (left.contains e.1 && right.contains e.2) && compatible e.1 e.2) = true := by
    decide +kernel
  intro e he
  have r := List.all_eq_true.mp check e he
  simp only [Bool.and_eq_true,List.contains_iff_mem] at r
  exact ⟨r.1.1,r.1.2,r.2⟩

theorem optimum : (∀ m, Valid m → 66 ≤ cost m) ∧
    (Valid packing ∧ cost packing = 66) :=
  ⟨fun _ h => lower h, witness, by decide +kernel⟩

#print axioms exact_tree
#print axioms shape
#print axioms optimum
end Packing159
