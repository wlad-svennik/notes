import Std

/- This is a separate finite optimization problem. The two trees, the relay
   test, and the pattern that eliminates a dedicated comparison are fixed. -/
namespace Packing160
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

-- Leaf indices 0 through 5 are A, B, C, Z, *, +. Missing children use 87.
-- C has an extra virtual Z edge on 1 for the relay test.
def children : Array (Nat × Nat) := #[(87, 87),(87, 87),(3, 87),(87, 87),(87, 87),(87, 87),(3, 5),(6, 4),(2, 4),(1, 8),(4, 9),(10, 5),(11, 7),(2, 12),(3, 8),(3, 4),(14, 15),(4, 5),(5, 17),(18, 15),(10, 0),(19, 20),(19, 0),(9, 22),(21, 23),(16, 24),(1, 0),(17, 26),(27, 10),(4, 28),(25, 29),(13, 30),(2, 0),(32, 4),(33, 9),(19, 34),(31, 35),(7, 36),(11, 0),(19, 38),(32, 5),(3, 17),(4, 4),(41, 42),(5, 43),(40, 44),(7, 45),(3, 46),(19, 15),(33, 41),(48, 49),(2, 17),(51, 0),(4, 46),(52, 53),(1, 4),(2, 55),(54, 56),(33, 26),(58, 4),(57, 59),(17, 28),(51, 42),(33, 20),(1, 63),(62, 64),(27, 65),(61, 66),(60, 67),(50, 68),(69, 42),(47, 70),(4, 71),(39, 72),(6, 43),(51, 74),(58, 17),(14, 42),(1, 77),(76, 78),(75, 79),(32, 80),(81, 17),(73, 82),(37, 83),(1, 84),(14, 5)]
def root : Nat := 85
def header : Nat := 86
def left : List Nat := [6,7,9,10,11,13,14,16,17,18,19,21,25,27,31,32,33,37,39,40,41,47,48,50,51,52,54,57,58,60,61,62,69,73,75,76,81,86]
def right : List Nat := [7,8,9,10,12,15,17,20,22,23,24,26,28,29,30,34,35,36,38,41,42,43,44,45,46,49,53,55,56,59,63,64,65,66,67,68,70,71,72,74,77,78,79,80,82,83,84,85]
def packing : List (Nat × Nat) := [(6, 15),(7, 7),(51, 8),(9, 9),(10, 10),(11, 20),(14, 38),(17, 17),(18, 44),(21, 63),(48, 22),(52, 26),(61, 29),(33, 42),(58, 34),(40, 55),(41, 41),(47, 53),(76, 59),(86, 77)]
def cover : List Nat := [6,7,51,9,10,11,14,17,18,21,48,52,61,33,58,40,41,47,76,86]

def forks := (List.range 81).map (· + 6)
def kids (i : Nat) := children[i]?.getD (87,87)
def l (i : Nat) := (kids i).1
def r (i : Nat) := (kids i).2
def render : Nat → Nat → List Char
 | 0, _ => ['?']
 | n+1, q =>
    if q < 6 then [("ABCZ*+".toList[q]?).getD '?']
    else '(' :: (render n (l q) ++ render n (r q) ++ [')'])

def rowChars : List (List Char) := [['B','Z','+','*','C','*','B','C','*','+','Z','+','*','Z','C','*','Z','*','+','*','+','Z','*','*'],
  ['B','C','*','A','B','C','*','+','*','+','Z','*','A','*','*','+'],
  ['B','A','*','B','C','*','+','*','+','Z','*','C','A','*','B','C','*','+','*','+','Z','*','*'],
  ['B','C','*','+','A','*','Z','Z','+','*','C','A','+','+','Z','*','+','*','*','+','*','+','Z','*','Z','*'],
  ['C','A','*','Z','*','+','C','*','+','A','*','Z','+','*','C','A','+','+','Z','*','+','*','*'],
  ['C','B','*','C','A','*','B','A','*','*','+','*','+'],
  ['B','A','*','B','C','*','*','+','B','A','C','*','+','*','*'],
  ['B','C','A','*','*','B','C','*','A','*','*'],
  ['C','A','C','*','+','Z','+','Z','*','+','*','*'],
  ['C','A','*','B','A','*','+','B','Z','C','*','*','*','*','+']]

def order : List Char := ['8','.','2',',','4','.','0',',','5','.','0',',','7','.','0',',','6','.','2',',','0','.','1',',','3','.','2',',','1','.','0',',','2','.','3',',','9','.','0',',',' ']
def wiring : List Char := [' ','6','7',' ','7','0',' ','7','1',' ','7',' ','-','1',' ','-','1','1',' ','3',' ','4',' ','6',' ','4','1',' ','1',' ','8',' ','4',' ','-','2','2',' ','9',' ','7',' ','1','0',' ','1','1',' ','2',' ','-','1','9',' ','-','1','2',' ','6',' ','1','3',' ','5',' ','4',' ','-','6','1',' ','5',' ','6',' ','1','6',' ','1','0',' ','-','4','0',' ','3','8',' ','8',' ','1','9',' ','1','8',' ','2','0',' ','1','4',' ','4','2',' ','1','5',' ','9',' ','2','2',' ','4','8',' ','2','1',' ','2','4',' ','1','2',' ','0',' ','2',' ','4',' ','-','6','7',' ','4','6',' ','1','7',' ','2','8',' ','2','5',' ','2','9',' ','7',' ','1','3',' ','1','7',' ','-','1','1',' ','-','4','6',' ','1','5',' ','3',' ','2','7',' ','3','3',' ','1','6',' ','3','2',' ','3','5',' ','7',' ','3','6',' ','-','3','4',' ','-','1','8',' ','1','7',' ','3','3',' ','2','7',' ','3','9',' ','3','8',' ','-','3','4',' ','2',' ','0',' ','-','5','1',' ','3','7',' ','4','2',' ','3','2',' ','2',' ','4','4',' ','4','3',' ','-','2','3',' ','2','7',' ','6','2',' ','4','5',' ','2','3',' ','-','2','3',' ','2','7',' ','4','1',' ','1','8',' ','1',' ','5','0',' ','4','9',' ','5','1',' ','2','2',' ','5','2',' ','4','8',' ','5','3',' ','4','7',' ','5','4',' ','4','0',' ','2','7',' ','5','5',' ','5','6',' ','3','7',' ','5','7',' ','4',' ','5','8',' ','3','1',' ','3','4',' ','6',' ','6','0',' ','4','1',' ','-','4','9',' ','4','6',' ','7','1',' ','1',' ','6','3',' ','6','2',' ','6','4',' ','6','1',' ','6','5',' ','2','6',' ','1','5',' ','6','6',' ','6','7',' ','5','9',' ','6','8',' ','3','0',' ','6','9',' ','1',' ','-','6','0',' ','1','3','\n']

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
    children.size = 87 ∧ (forks.map kids).Nodup ∧
    (forks.all fun q => l q < q && r q < q) = true ∧
    (forks.all fun q => q == root || q == header ||
      forks.any fun p => l p == q || r p == q) = true := by
  decide +kernel

def slots (f : Nat → Nat) (start : Nat) :=
  forks.filter fun x => x == start || forks.any fun y => f y == x

theorem entries :
    slots l header = left ∧ slots r root = right ∧
    left.length = 38 ∧ right.length = 48 := by decide +kernel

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

theorem limit {m} (h : Valid m) : m.length ≤ 20 := by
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

theorem lower {m} (h : Valid m) : 67 ≤ cost m := by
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

theorem optimum : (∀ m, Valid m → 67 ≤ cost m) ∧
    (Valid packing ∧ cost packing = 67) :=
  ⟨fun _ h => lower h, witness, by decide +kernel⟩

#print axioms exact_tree
#print axioms shape
#print axioms optimum
end Packing160
