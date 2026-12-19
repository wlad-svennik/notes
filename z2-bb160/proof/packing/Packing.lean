import Std

/- This is a separate finite optimization problem. The two trees, the relay
   test, and the pattern that eliminates a dedicated comparison are fixed. -/
namespace Packing160
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

-- Leaf indices 0 through 5 are A, B, C, Z, *, +. Missing children use 87.
-- C has an extra virtual Z edge on 1 for the relay test.
def children : Array (Nat × Nat) := #[(87, 87),(87, 87),(3, 87),(87, 87),(87, 87),(87, 87),(3, 5),(6, 4),(7, 0),(2, 8),(2, 4),(1, 10),(4, 11),(12, 5),(4, 5),(3, 14),(3, 4),(15, 16),(8, 17),(5, 14),(19, 16),(12, 0),(20, 21),(22, 11),(20, 0),(23, 24),(1, 0),(14, 26),(27, 12),(28, 20),(2, 0),(30, 12),(31, 20),(29, 32),(4, 33),(13, 0),(34, 35),(25, 36),(18, 37),(38, 4),(13, 39),(9, 40),(30, 5),(4, 4),(15, 43),(5, 44),(42, 45),(7, 46),(3, 47),(20, 16),(30, 4),(2, 14),(51, 0),(4, 47),(52, 53),(1, 4),(2, 55),(50, 26),(56, 57),(54, 58),(4, 14),(59, 60),(28, 27),(61, 62),(15, 63),(50, 64),(49, 65),(51, 43),(50, 21),(1, 68),(67, 69),(66, 70),(71, 43),(48, 72),(6, 44),(51, 74),(75, 57),(3, 10),(77, 43),(1, 78),(14, 79),(76, 80),(30, 81),(82, 14),(73, 83),(41, 84),(77, 5)]
def root : Nat := 85
def header : Nat := 86
def left : List Nat := [6,7,8,9,12,13,14,15,18,19,20,22,23,25,27,28,29,30,31,34,38,41,42,48,49,50,51,52,54,56,59,61,66,67,71,73,75,76,77,82,86]
def right : List Nat := [8,10,11,12,14,16,17,20,21,24,26,27,32,33,35,36,37,39,40,43,44,45,46,47,53,55,57,58,60,62,63,64,65,68,69,70,72,74,78,79,80,81,83,84,85]
def packing : List (Nat × Nat) := [(6, 16),(8, 8),(51, 10),(77, 11),(12, 12),(13, 21),(14, 14),(15, 60),(31, 17),(19, 45),(20, 20),(22, 68),(49, 24),(52, 26),(27, 27),(30, 35),(42, 55),(50, 43),(48, 53),(86, 78)]
def cover : List Nat := [6,8,51,77,12,13,14,15,31,19,20,22,49,52,27,30,42,50,48,86]

def forks := (List.range 81).map (· + 6)
def kids (i : Nat) := children[i]?.getD (87,87)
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
  ['B','C','*','+','A','*','Z','Z','+','*','C','A','+','+','Z','*','+','*','*','+','*','+','Z','*','Z','*'],
  ['C','A','*','Z','*','+','C','*','+','A','*','Z','+','*','C','A','+','+','Z','*','+','*','*'],
  ['C','B','*','C','A','*','B','A','*','*','+','*','+'],
  ['B','A','*','B','C','*','*','+','B','A','C','*','+','*','*'],
  ['B','C','A','*','*','B','C','*','A','*','*'],
  ['C','A','C','*','+','Z','+','Z','*','+','*','*'],
  ['C','A','*','B','A','*','+','B','Z','C','*','*','*','*','+']]

def order : List Char := ['8','.','2',',','4','.','0',',','5','.','0',',','7','.','0',',','6','.','2',',','0','.','1',',','3','.','2',',','1','.','0',',','2','.','3',',','9','.','0',',',' ']
def wiring : List Char := [' ','6','7',' ','7','0',' ','7','1',' ','7',' ','-','1',' ','-','3','2',' ','3',' ','4',' ','6',' ','0',' ','7',' ','8',' ','2',' ','6','3',' ','4',' ','-','2','0',' ','1','0',' ','5',' ','4',' ','1','2',' ','-','4','1',' ','2','4',' ','8',' ','-','6','1',' ','5',' ','6',' ','1','5',' ','1','1',' ','-','5','3',' ','6','3',' ','1','7',' ','3','9',' ','1','8',' ','4','2',' ','1','2',' ','1','0',' ','2','0',' ','1','6',' ','2','1',' ','0',' ','-','3','3',' ','-','2','2',' ','-','5','2',' ','1','6',' ','2','4',' ','2','5',' ','2','2',' ','2','6',' ','4',' ','2','3',' ','2','7',' ','2','8',' ','1','9',' ','2','9',' ','1','4',' ','4',' ','3','0',' ','3','1',' ','1','1',' ','3','2',' ','9',' ','-','3','2',' ','-','4','5',' ','4','0',' ','1','3',' ','1','5',' ','3','4',' ','3','6',' ','7',' ','3','7',' ','-','4','1',' ','-','1','7',' ','1','6',' ','4',' ','-','6','8',' ','-','3','5',' ','2',' ','0',' ','-','5','6',' ','3','8',' ','4','2',' ','3','4',' ','2',' ','4','2',' ','4','0',' ','4','5',' ','4','4',' ','4','6',' ','4','3',' ','1','3',' ','4','7',' ','2','0',' ','2','1',' ','4','9',' ','4','8',' ','5','0',' ','1','3',' ','5','1',' ','4','0',' ','5','2',' ','3','9',' ','4','0',' ','4','1',' ','1','7',' ','1',' ','5','5',' ','5','4',' ','5','6',' ','5','3',' ','4','0',' ','5','7',' ','5','8',' ','3','8',' ','3','5',' ','6',' ','6','0',' ','4','1',' ','4','5',' ','6','1',' ','4','1',' ','-','4','4',' ','7','1',' ','1',' ','6','4',' ','1','2',' ','6','5',' ','6','2',' ','6','6',' ','2','3',' ','1','2',' ','6','7',' ','6','8',' ','5','9',' ','6','9',' ','3','3',' ','-','6','0',' ','6','3','\n']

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
    left.length = 41 ∧ right.length = 45 := by decide +kernel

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
