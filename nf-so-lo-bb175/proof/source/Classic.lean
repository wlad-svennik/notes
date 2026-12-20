import Published
import BinaryTM
import Lean.Elab.Term

-- A second reading of the file using the upstream NFCS.Binary parser.
namespace NFCS.Binary
open Lean Meta Elab Term

/-- Read every line as a current state, a read bit, a write bit, a direction
and a target. Accept exactly two ordered rows for each numbered working state. -/
elab "classicTable% " input:term : term => do
  let raw ← whnf (← elabTerm input (some (Lean.mkConst ``String)))
  let .lit (.strVal body) := raw | throwError "Expected a literal machine file"
  unless body.endsWith "\n" do throwError "Missing final newline"
  let lines := (body.splitOn "\n").dropLast
  unless lines.length % 2 == 0 do throwError "Missing a transition"
  let mut rows : Array Lean.Expr := #[]
  for line in lines do
    let [state,bit,write,direction,next] := line.splitOn " " | throwError "Expected five columns"
    unless state.toNat? == some (rows.size/2) && bit.toNat? == some (rows.size%2) do
      throwError "Missing, repeated, or out-of-order state/bit"
    let b ← match write with
      | "0" => pure false
      | "1" => pure true
      | _ => throwError "Invalid write symbol"
    let dir ← match direction with
      | "L" => pure (Lean.mkConst ``Move.left)
      | "R" => pure (Lean.mkConst ``Move.right)
      | _ => throwError "Invalid head direction"
    let some n := next.toNat? | throwError "Invalid target"
    unless n ≤ lines.length/2 do throwError "State lies beyond the halt label"
    rows := rows.push (mkApp3 (Lean.mkConst ``Instr.mk) (toExpr b) dir (toExpr n))
  return mkApp (Lean.mkConst ``Table.mk) (← mkArrayLit (Lean.mkConst ``Instr) rows.toList)


set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def compact : Table := classicTable% (include_str "machine.tm")
theorem count : compact.states = 175 := rfl
theorem states_eq : compact.states = Published.machine.1 := rfl
theorem valid : validRows compact = true := by decide +kernel
theorem single_stop : haltEdges compact = 1 := by decide +kernel

-- Explicit spanning tree. Each edge reduces directly against the parsed table.
private theorem reach0 : Accessible compact 0 := .initial
private theorem reach38 : Accessible compact 38 :=
  Accessible.transition reach0 (by decide) false
private theorem reach22 : Accessible compact 22 :=
  Accessible.transition reach0 (by decide) true
private theorem reach8 : Accessible compact 8 :=
  Accessible.transition reach38 (by decide) false
private theorem reach21 : Accessible compact 21 :=
  Accessible.transition reach22 (by decide) false
private theorem reach7 : Accessible compact 7 :=
  Accessible.transition reach8 (by decide) false
private theorem reach20 : Accessible compact 20 :=
  Accessible.transition reach21 (by decide) false
private theorem reach47 : Accessible compact 47 :=
  Accessible.transition reach7 (by decide) false
private theorem reach19 : Accessible compact 19 :=
  Accessible.transition reach20 (by decide) false
private theorem reach2 : Accessible compact 2 :=
  Accessible.transition reach47 (by decide) false
private theorem reach18 : Accessible compact 18 :=
  Accessible.transition reach19 (by decide) false
private theorem reach4 : Accessible compact 4 :=
  Accessible.transition reach2 (by decide) false
private theorem reach17 : Accessible compact 17 :=
  Accessible.transition reach18 (by decide) false
private theorem reach6 : Accessible compact 6 :=
  Accessible.transition reach4 (by decide) false
private theorem reach5 : Accessible compact 5 :=
  Accessible.transition reach4 (by decide) true
private theorem reach16 : Accessible compact 16 :=
  Accessible.transition reach17 (by decide) false
private theorem reach3 : Accessible compact 3 :=
  Accessible.transition reach6 (by decide) false
private theorem reach32 : Accessible compact 32 :=
  Accessible.transition reach5 (by decide) false
private theorem reach26 : Accessible compact 26 :=
  Accessible.transition reach3 (by decide) false
private theorem reach31 : Accessible compact 31 :=
  Accessible.transition reach32 (by decide) false
private theorem reach27 : Accessible compact 27 :=
  Accessible.transition reach26 (by decide) false
private theorem reach45 : Accessible compact 45 :=
  Accessible.transition reach31 (by decide) false
private theorem reach28 : Accessible compact 28 :=
  Accessible.transition reach31 (by decide) true
private theorem reach25 : Accessible compact 25 :=
  Accessible.transition reach27 (by decide) true
private theorem reach65 : Accessible compact 65 :=
  Accessible.transition reach45 (by decide) true
private theorem reach29 : Accessible compact 29 :=
  Accessible.transition reach28 (by decide) false
private theorem reach127 : Accessible compact 127 :=
  Accessible.transition reach65 (by decide) true
private theorem reach30 : Accessible compact 30 :=
  Accessible.transition reach29 (by decide) false
private theorem reach120 : Accessible compact 120 :=
  Accessible.transition reach127 (by decide) false
private theorem reach128 : Accessible compact 128 :=
  Accessible.transition reach127 (by decide) true
private theorem reach112 : Accessible compact 112 :=
  Accessible.transition reach120 (by decide) false
private theorem reach62 : Accessible compact 62 :=
  Accessible.transition reach120 (by decide) true
private theorem reach129 : Accessible compact 129 :=
  Accessible.transition reach128 (by decide) false
private theorem reach124 : Accessible compact 124 :=
  Accessible.transition reach128 (by decide) true
private theorem reach126 : Accessible compact 126 :=
  Accessible.transition reach112 (by decide) false
private theorem reach113 : Accessible compact 113 :=
  Accessible.transition reach112 (by decide) true
private theorem reach68 : Accessible compact 68 :=
  Accessible.transition reach62 (by decide) false
private theorem reach41 : Accessible compact 41 :=
  Accessible.transition reach62 (by decide) true
private theorem reach111 : Accessible compact 111 :=
  Accessible.transition reach129 (by decide) false
private theorem reach116 : Accessible compact 116 :=
  Accessible.transition reach129 (by decide) true
private theorem reach123 : Accessible compact 123 :=
  Accessible.transition reach124 (by decide) true
private theorem reach1 : Accessible compact 1 :=
  Accessible.transition reach126 (by decide) false
private theorem reach49 : Accessible compact 49 :=
  Accessible.transition reach126 (by decide) true
private theorem reach55 : Accessible compact 55 :=
  Accessible.transition reach113 (by decide) true
private theorem reach67 : Accessible compact 67 :=
  Accessible.transition reach68 (by decide) false
private theorem reach60 : Accessible compact 60 :=
  Accessible.transition reach68 (by decide) true
private theorem reach34 : Accessible compact 34 :=
  Accessible.transition reach41 (by decide) false
private theorem reach36 : Accessible compact 36 :=
  Accessible.transition reach41 (by decide) true
private theorem reach48 : Accessible compact 48 :=
  Accessible.transition reach111 (by decide) false
private theorem reach76 : Accessible compact 76 :=
  Accessible.transition reach111 (by decide) true
private theorem reach92 : Accessible compact 92 :=
  Accessible.transition reach116 (by decide) false
private theorem reach115 : Accessible compact 115 :=
  Accessible.transition reach116 (by decide) true
private theorem reach122 : Accessible compact 122 :=
  Accessible.transition reach123 (by decide) false
private theorem reach46 : Accessible compact 46 :=
  Accessible.transition reach1 (by decide) true
private theorem reach9 : Accessible compact 9 :=
  Accessible.transition reach49 (by decide) false
private theorem reach10 : Accessible compact 10 :=
  Accessible.transition reach67 (by decide) false
private theorem reach66 : Accessible compact 66 :=
  Accessible.transition reach67 (by decide) true
private theorem reach58 : Accessible compact 58 :=
  Accessible.transition reach60 (by decide) false
private theorem reach33 : Accessible compact 33 :=
  Accessible.transition reach60 (by decide) true
private theorem reach14 : Accessible compact 14 :=
  Accessible.transition reach34 (by decide) false
private theorem reach125 : Accessible compact 125 :=
  Accessible.transition reach36 (by decide) true
private theorem reach61 : Accessible compact 61 :=
  Accessible.transition reach48 (by decide) false
private theorem reach40 : Accessible compact 40 :=
  Accessible.transition reach76 (by decide) false
private theorem reach52 : Accessible compact 52 :=
  Accessible.transition reach92 (by decide) false
private theorem reach59 : Accessible compact 59 :=
  Accessible.transition reach115 (by decide) false
private theorem reach114 : Accessible compact 114 :=
  Accessible.transition reach115 (by decide) true
private theorem reach121 : Accessible compact 121 :=
  Accessible.transition reach122 (by decide) true
private theorem reach43 : Accessible compact 43 :=
  Accessible.transition reach46 (by decide) false
private theorem reach75 : Accessible compact 75 :=
  Accessible.transition reach66 (by decide) false
private theorem reach53 : Accessible compact 53 :=
  Accessible.transition reach58 (by decide) true
private theorem reach13 : Accessible compact 13 :=
  Accessible.transition reach33 (by decide) false
private theorem reach24 : Accessible compact 24 :=
  Accessible.transition reach33 (by decide) true
private theorem reach42 : Accessible compact 42 :=
  Accessible.transition reach61 (by decide) false
private theorem reach95 : Accessible compact 95 :=
  Accessible.transition reach61 (by decide) true
private theorem reach174 : Accessible compact 174 :=
  Accessible.transition reach40 (by decide) false
private theorem reach119 : Accessible compact 119 :=
  Accessible.transition reach40 (by decide) true
private theorem reach12 : Accessible compact 12 :=
  Accessible.transition reach52 (by decide) false
private theorem reach15 : Accessible compact 15 :=
  Accessible.transition reach59 (by decide) false
private theorem reach39 : Accessible compact 39 :=
  Accessible.transition reach114 (by decide) false
private theorem reach44 : Accessible compact 44 :=
  Accessible.transition reach43 (by decide) true
private theorem reach93 : Accessible compact 93 :=
  Accessible.transition reach75 (by decide) false
private theorem reach54 : Accessible compact 54 :=
  Accessible.transition reach53 (by decide) false
private theorem reach23 : Accessible compact 23 :=
  Accessible.transition reach24 (by decide) false
private theorem reach51 : Accessible compact 51 :=
  Accessible.transition reach42 (by decide) true
private theorem reach81 : Accessible compact 81 :=
  Accessible.transition reach95 (by decide) true
private theorem reach69 : Accessible compact 69 :=
  Accessible.transition reach174 (by decide) true
private theorem reach63 : Accessible compact 63 :=
  Accessible.transition reach119 (by decide) false
private theorem reach11 : Accessible compact 11 :=
  Accessible.transition reach12 (by decide) false
private theorem reach35 : Accessible compact 35 :=
  Accessible.transition reach39 (by decide) false
private theorem reach37 : Accessible compact 37 :=
  Accessible.transition reach39 (by decide) true
private theorem reach175 : Accessible compact 175 :=
  Accessible.transition reach44 (by decide) false
private theorem reach57 : Accessible compact 57 :=
  Accessible.transition reach54 (by decide) true
private theorem reach50 : Accessible compact 50 :=
  Accessible.transition reach51 (by decide) false
private theorem reach96 : Accessible compact 96 :=
  Accessible.transition reach81 (by decide) false
private theorem reach106 : Accessible compact 106 :=
  Accessible.transition reach81 (by decide) true
private theorem reach64 : Accessible compact 64 :=
  Accessible.transition reach69 (by decide) true
private theorem reach118 : Accessible compact 118 :=
  Accessible.transition reach63 (by decide) false
private theorem reach103 : Accessible compact 103 :=
  Accessible.transition reach63 (by decide) true
private theorem reach56 : Accessible compact 56 :=
  Accessible.transition reach57 (by decide) false
private theorem reach150 : Accessible compact 150 :=
  Accessible.transition reach96 (by decide) false
private theorem reach72 : Accessible compact 72 :=
  Accessible.transition reach96 (by decide) true
private theorem reach105 : Accessible compact 105 :=
  Accessible.transition reach106 (by decide) false
private theorem reach117 : Accessible compact 117 :=
  Accessible.transition reach118 (by decide) true
private theorem reach144 : Accessible compact 144 :=
  Accessible.transition reach103 (by decide) false
private theorem reach84 : Accessible compact 84 :=
  Accessible.transition reach150 (by decide) false
private theorem reach135 : Accessible compact 135 :=
  Accessible.transition reach150 (by decide) true
private theorem reach71 : Accessible compact 71 :=
  Accessible.transition reach72 (by decide) false
private theorem reach104 : Accessible compact 104 :=
  Accessible.transition reach105 (by decide) false
private theorem reach82 : Accessible compact 82 :=
  Accessible.transition reach105 (by decide) true
private theorem reach173 : Accessible compact 173 :=
  Accessible.transition reach117 (by decide) false
private theorem reach136 : Accessible compact 136 :=
  Accessible.transition reach144 (by decide) false
private theorem reach138 : Accessible compact 138 :=
  Accessible.transition reach144 (by decide) true
private theorem reach83 : Accessible compact 83 :=
  Accessible.transition reach84 (by decide) true
private theorem reach134 : Accessible compact 134 :=
  Accessible.transition reach135 (by decide) false
private theorem reach73 : Accessible compact 73 :=
  Accessible.transition reach104 (by decide) true
private theorem reach139 : Accessible compact 139 :=
  Accessible.transition reach82 (by decide) false
private theorem reach97 : Accessible compact 97 :=
  Accessible.transition reach82 (by decide) true
private theorem reach172 : Accessible compact 172 :=
  Accessible.transition reach173 (by decide) false
private theorem reach87 : Accessible compact 87 :=
  Accessible.transition reach173 (by decide) true
private theorem reach146 : Accessible compact 146 :=
  Accessible.transition reach136 (by decide) false
private theorem reach164 : Accessible compact 164 :=
  Accessible.transition reach136 (by decide) true
private theorem reach79 : Accessible compact 79 :=
  Accessible.transition reach83 (by decide) false
private theorem reach133 : Accessible compact 133 :=
  Accessible.transition reach134 (by decide) false
private theorem reach145 : Accessible compact 145 :=
  Accessible.transition reach139 (by decide) true
private theorem reach171 : Accessible compact 171 :=
  Accessible.transition reach172 (by decide) false
private theorem reach86 : Accessible compact 86 :=
  Accessible.transition reach87 (by decide) false
private theorem reach74 : Accessible compact 74 :=
  Accessible.transition reach87 (by decide) true
private theorem reach143 : Accessible compact 143 :=
  Accessible.transition reach146 (by decide) false
private theorem reach163 : Accessible compact 163 :=
  Accessible.transition reach164 (by decide) false
private theorem reach161 : Accessible compact 161 :=
  Accessible.transition reach164 (by decide) true
private theorem reach88 : Accessible compact 88 :=
  Accessible.transition reach79 (by decide) false
private theorem reach77 : Accessible compact 77 :=
  Accessible.transition reach79 (by decide) true
private theorem reach110 : Accessible compact 110 :=
  Accessible.transition reach133 (by decide) true
private theorem reach170 : Accessible compact 170 :=
  Accessible.transition reach171 (by decide) false
private theorem reach91 : Accessible compact 91 :=
  Accessible.transition reach171 (by decide) true
private theorem reach85 : Accessible compact 85 :=
  Accessible.transition reach86 (by decide) false
private theorem reach70 : Accessible compact 70 :=
  Accessible.transition reach74 (by decide) true
private theorem reach142 : Accessible compact 142 :=
  Accessible.transition reach143 (by decide) true
private theorem reach162 : Accessible compact 162 :=
  Accessible.transition reach163 (by decide) false
private theorem reach89 : Accessible compact 89 :=
  Accessible.transition reach163 (by decide) true
private theorem reach160 : Accessible compact 160 :=
  Accessible.transition reach161 (by decide) false
private theorem reach132 : Accessible compact 132 :=
  Accessible.transition reach161 (by decide) true
private theorem reach169 : Accessible compact 169 :=
  Accessible.transition reach170 (by decide) false
private theorem reach109 : Accessible compact 109 :=
  Accessible.transition reach170 (by decide) true
private theorem reach90 : Accessible compact 90 :=
  Accessible.transition reach91 (by decide) false
private theorem reach80 : Accessible compact 80 :=
  Accessible.transition reach85 (by decide) true
private theorem reach131 : Accessible compact 131 :=
  Accessible.transition reach142 (by decide) true
private theorem reach130 : Accessible compact 130 :=
  Accessible.transition reach132 (by decide) true
private theorem reach168 : Accessible compact 168 :=
  Accessible.transition reach169 (by decide) false
private theorem reach108 : Accessible compact 108 :=
  Accessible.transition reach109 (by decide) false
private theorem reach99 : Accessible compact 99 :=
  Accessible.transition reach109 (by decide) true
private theorem reach78 : Accessible compact 78 :=
  Accessible.transition reach80 (by decide) true
private theorem reach159 : Accessible compact 159 :=
  Accessible.transition reach130 (by decide) false
private theorem reach167 : Accessible compact 167 :=
  Accessible.transition reach168 (by decide) false
private theorem reach155 : Accessible compact 155 :=
  Accessible.transition reach168 (by decide) true
private theorem reach107 : Accessible compact 107 :=
  Accessible.transition reach108 (by decide) false
private theorem reach102 : Accessible compact 102 :=
  Accessible.transition reach108 (by decide) true
private theorem reach98 : Accessible compact 98 :=
  Accessible.transition reach99 (by decide) false
private theorem reach94 : Accessible compact 94 :=
  Accessible.transition reach99 (by decide) true
private theorem reach158 : Accessible compact 158 :=
  Accessible.transition reach159 (by decide) true
private theorem reach166 : Accessible compact 166 :=
  Accessible.transition reach167 (by decide) false
private theorem reach156 : Accessible compact 156 :=
  Accessible.transition reach167 (by decide) true
private theorem reach154 : Accessible compact 154 :=
  Accessible.transition reach155 (by decide) false
private theorem reach137 : Accessible compact 137 :=
  Accessible.transition reach155 (by decide) true
private theorem reach101 : Accessible compact 101 :=
  Accessible.transition reach102 (by decide) true
private theorem reach157 : Accessible compact 157 :=
  Accessible.transition reach158 (by decide) true
private theorem reach165 : Accessible compact 165 :=
  Accessible.transition reach166 (by decide) true
private theorem reach153 : Accessible compact 153 :=
  Accessible.transition reach154 (by decide) true
private theorem reach100 : Accessible compact 100 :=
  Accessible.transition reach101 (by decide) false
private theorem reach152 : Accessible compact 152 :=
  Accessible.transition reach153 (by decide) false
private theorem reach141 : Accessible compact 141 :=
  Accessible.transition reach153 (by decide) true
private theorem reach151 : Accessible compact 151 :=
  Accessible.transition reach152 (by decide) false
private theorem reach149 : Accessible compact 149 :=
  Accessible.transition reach152 (by decide) true
private theorem reach140 : Accessible compact 140 :=
  Accessible.transition reach141 (by decide) true
private theorem reach148 : Accessible compact 148 :=
  Accessible.transition reach149 (by decide) false
private theorem reach147 : Accessible compact 147 :=
  Accessible.transition reach149 (by decide) true

private theorem extendReach {n} (prior : ∀ q, q < n → Accessible compact q)
    (last : Accessible compact n) (q) (h : q < n+1) : Accessible compact q :=
  (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h)).elim (fun e => e.symm ▸ last) (prior q)

private theorem range0 (q) (h : q < 1) : Accessible compact q := by
  have e : q = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ h)
  exact e.symm ▸ reach0
private theorem range1 : ∀ q, q < 2 → Accessible compact q := extendReach range0 reach1
private theorem range2 : ∀ q, q < 3 → Accessible compact q := extendReach range1 reach2
private theorem range3 : ∀ q, q < 4 → Accessible compact q := extendReach range2 reach3
private theorem range4 : ∀ q, q < 5 → Accessible compact q := extendReach range3 reach4
private theorem range5 : ∀ q, q < 6 → Accessible compact q := extendReach range4 reach5
private theorem range6 : ∀ q, q < 7 → Accessible compact q := extendReach range5 reach6
private theorem range7 : ∀ q, q < 8 → Accessible compact q := extendReach range6 reach7
private theorem range8 : ∀ q, q < 9 → Accessible compact q := extendReach range7 reach8
private theorem range9 : ∀ q, q < 10 → Accessible compact q := extendReach range8 reach9
private theorem range10 : ∀ q, q < 11 → Accessible compact q := extendReach range9 reach10
private theorem range11 : ∀ q, q < 12 → Accessible compact q := extendReach range10 reach11
private theorem range12 : ∀ q, q < 13 → Accessible compact q := extendReach range11 reach12
private theorem range13 : ∀ q, q < 14 → Accessible compact q := extendReach range12 reach13
private theorem range14 : ∀ q, q < 15 → Accessible compact q := extendReach range13 reach14
private theorem range15 : ∀ q, q < 16 → Accessible compact q := extendReach range14 reach15
private theorem range16 : ∀ q, q < 17 → Accessible compact q := extendReach range15 reach16
private theorem range17 : ∀ q, q < 18 → Accessible compact q := extendReach range16 reach17
private theorem range18 : ∀ q, q < 19 → Accessible compact q := extendReach range17 reach18
private theorem range19 : ∀ q, q < 20 → Accessible compact q := extendReach range18 reach19
private theorem range20 : ∀ q, q < 21 → Accessible compact q := extendReach range19 reach20
private theorem range21 : ∀ q, q < 22 → Accessible compact q := extendReach range20 reach21
private theorem range22 : ∀ q, q < 23 → Accessible compact q := extendReach range21 reach22
private theorem range23 : ∀ q, q < 24 → Accessible compact q := extendReach range22 reach23
private theorem range24 : ∀ q, q < 25 → Accessible compact q := extendReach range23 reach24
private theorem range25 : ∀ q, q < 26 → Accessible compact q := extendReach range24 reach25
private theorem range26 : ∀ q, q < 27 → Accessible compact q := extendReach range25 reach26
private theorem range27 : ∀ q, q < 28 → Accessible compact q := extendReach range26 reach27
private theorem range28 : ∀ q, q < 29 → Accessible compact q := extendReach range27 reach28
private theorem range29 : ∀ q, q < 30 → Accessible compact q := extendReach range28 reach29
private theorem range30 : ∀ q, q < 31 → Accessible compact q := extendReach range29 reach30
private theorem range31 : ∀ q, q < 32 → Accessible compact q := extendReach range30 reach31
private theorem range32 : ∀ q, q < 33 → Accessible compact q := extendReach range31 reach32
private theorem range33 : ∀ q, q < 34 → Accessible compact q := extendReach range32 reach33
private theorem range34 : ∀ q, q < 35 → Accessible compact q := extendReach range33 reach34
private theorem range35 : ∀ q, q < 36 → Accessible compact q := extendReach range34 reach35
private theorem range36 : ∀ q, q < 37 → Accessible compact q := extendReach range35 reach36
private theorem range37 : ∀ q, q < 38 → Accessible compact q := extendReach range36 reach37
private theorem range38 : ∀ q, q < 39 → Accessible compact q := extendReach range37 reach38
private theorem range39 : ∀ q, q < 40 → Accessible compact q := extendReach range38 reach39
private theorem range40 : ∀ q, q < 41 → Accessible compact q := extendReach range39 reach40
private theorem range41 : ∀ q, q < 42 → Accessible compact q := extendReach range40 reach41
private theorem range42 : ∀ q, q < 43 → Accessible compact q := extendReach range41 reach42
private theorem range43 : ∀ q, q < 44 → Accessible compact q := extendReach range42 reach43
private theorem range44 : ∀ q, q < 45 → Accessible compact q := extendReach range43 reach44
private theorem range45 : ∀ q, q < 46 → Accessible compact q := extendReach range44 reach45
private theorem range46 : ∀ q, q < 47 → Accessible compact q := extendReach range45 reach46
private theorem range47 : ∀ q, q < 48 → Accessible compact q := extendReach range46 reach47
private theorem range48 : ∀ q, q < 49 → Accessible compact q := extendReach range47 reach48
private theorem range49 : ∀ q, q < 50 → Accessible compact q := extendReach range48 reach49
private theorem range50 : ∀ q, q < 51 → Accessible compact q := extendReach range49 reach50
private theorem range51 : ∀ q, q < 52 → Accessible compact q := extendReach range50 reach51
private theorem range52 : ∀ q, q < 53 → Accessible compact q := extendReach range51 reach52
private theorem range53 : ∀ q, q < 54 → Accessible compact q := extendReach range52 reach53
private theorem range54 : ∀ q, q < 55 → Accessible compact q := extendReach range53 reach54
private theorem range55 : ∀ q, q < 56 → Accessible compact q := extendReach range54 reach55
private theorem range56 : ∀ q, q < 57 → Accessible compact q := extendReach range55 reach56
private theorem range57 : ∀ q, q < 58 → Accessible compact q := extendReach range56 reach57
private theorem range58 : ∀ q, q < 59 → Accessible compact q := extendReach range57 reach58
private theorem range59 : ∀ q, q < 60 → Accessible compact q := extendReach range58 reach59
private theorem range60 : ∀ q, q < 61 → Accessible compact q := extendReach range59 reach60
private theorem range61 : ∀ q, q < 62 → Accessible compact q := extendReach range60 reach61
private theorem range62 : ∀ q, q < 63 → Accessible compact q := extendReach range61 reach62
private theorem range63 : ∀ q, q < 64 → Accessible compact q := extendReach range62 reach63
private theorem range64 : ∀ q, q < 65 → Accessible compact q := extendReach range63 reach64
private theorem range65 : ∀ q, q < 66 → Accessible compact q := extendReach range64 reach65
private theorem range66 : ∀ q, q < 67 → Accessible compact q := extendReach range65 reach66
private theorem range67 : ∀ q, q < 68 → Accessible compact q := extendReach range66 reach67
private theorem range68 : ∀ q, q < 69 → Accessible compact q := extendReach range67 reach68
private theorem range69 : ∀ q, q < 70 → Accessible compact q := extendReach range68 reach69
private theorem range70 : ∀ q, q < 71 → Accessible compact q := extendReach range69 reach70
private theorem range71 : ∀ q, q < 72 → Accessible compact q := extendReach range70 reach71
private theorem range72 : ∀ q, q < 73 → Accessible compact q := extendReach range71 reach72
private theorem range73 : ∀ q, q < 74 → Accessible compact q := extendReach range72 reach73
private theorem range74 : ∀ q, q < 75 → Accessible compact q := extendReach range73 reach74
private theorem range75 : ∀ q, q < 76 → Accessible compact q := extendReach range74 reach75
private theorem range76 : ∀ q, q < 77 → Accessible compact q := extendReach range75 reach76
private theorem range77 : ∀ q, q < 78 → Accessible compact q := extendReach range76 reach77
private theorem range78 : ∀ q, q < 79 → Accessible compact q := extendReach range77 reach78
private theorem range79 : ∀ q, q < 80 → Accessible compact q := extendReach range78 reach79
private theorem range80 : ∀ q, q < 81 → Accessible compact q := extendReach range79 reach80
private theorem range81 : ∀ q, q < 82 → Accessible compact q := extendReach range80 reach81
private theorem range82 : ∀ q, q < 83 → Accessible compact q := extendReach range81 reach82
private theorem range83 : ∀ q, q < 84 → Accessible compact q := extendReach range82 reach83
private theorem range84 : ∀ q, q < 85 → Accessible compact q := extendReach range83 reach84
private theorem range85 : ∀ q, q < 86 → Accessible compact q := extendReach range84 reach85
private theorem range86 : ∀ q, q < 87 → Accessible compact q := extendReach range85 reach86
private theorem range87 : ∀ q, q < 88 → Accessible compact q := extendReach range86 reach87
private theorem range88 : ∀ q, q < 89 → Accessible compact q := extendReach range87 reach88
private theorem range89 : ∀ q, q < 90 → Accessible compact q := extendReach range88 reach89
private theorem range90 : ∀ q, q < 91 → Accessible compact q := extendReach range89 reach90
private theorem range91 : ∀ q, q < 92 → Accessible compact q := extendReach range90 reach91
private theorem range92 : ∀ q, q < 93 → Accessible compact q := extendReach range91 reach92
private theorem range93 : ∀ q, q < 94 → Accessible compact q := extendReach range92 reach93
private theorem range94 : ∀ q, q < 95 → Accessible compact q := extendReach range93 reach94
private theorem range95 : ∀ q, q < 96 → Accessible compact q := extendReach range94 reach95
private theorem range96 : ∀ q, q < 97 → Accessible compact q := extendReach range95 reach96
private theorem range97 : ∀ q, q < 98 → Accessible compact q := extendReach range96 reach97
private theorem range98 : ∀ q, q < 99 → Accessible compact q := extendReach range97 reach98
private theorem range99 : ∀ q, q < 100 → Accessible compact q := extendReach range98 reach99
private theorem range100 : ∀ q, q < 101 → Accessible compact q := extendReach range99 reach100
private theorem range101 : ∀ q, q < 102 → Accessible compact q := extendReach range100 reach101
private theorem range102 : ∀ q, q < 103 → Accessible compact q := extendReach range101 reach102
private theorem range103 : ∀ q, q < 104 → Accessible compact q := extendReach range102 reach103
private theorem range104 : ∀ q, q < 105 → Accessible compact q := extendReach range103 reach104
private theorem range105 : ∀ q, q < 106 → Accessible compact q := extendReach range104 reach105
private theorem range106 : ∀ q, q < 107 → Accessible compact q := extendReach range105 reach106
private theorem range107 : ∀ q, q < 108 → Accessible compact q := extendReach range106 reach107
private theorem range108 : ∀ q, q < 109 → Accessible compact q := extendReach range107 reach108
private theorem range109 : ∀ q, q < 110 → Accessible compact q := extendReach range108 reach109
private theorem range110 : ∀ q, q < 111 → Accessible compact q := extendReach range109 reach110
private theorem range111 : ∀ q, q < 112 → Accessible compact q := extendReach range110 reach111
private theorem range112 : ∀ q, q < 113 → Accessible compact q := extendReach range111 reach112
private theorem range113 : ∀ q, q < 114 → Accessible compact q := extendReach range112 reach113
private theorem range114 : ∀ q, q < 115 → Accessible compact q := extendReach range113 reach114
private theorem range115 : ∀ q, q < 116 → Accessible compact q := extendReach range114 reach115
private theorem range116 : ∀ q, q < 117 → Accessible compact q := extendReach range115 reach116
private theorem range117 : ∀ q, q < 118 → Accessible compact q := extendReach range116 reach117
private theorem range118 : ∀ q, q < 119 → Accessible compact q := extendReach range117 reach118
private theorem range119 : ∀ q, q < 120 → Accessible compact q := extendReach range118 reach119
private theorem range120 : ∀ q, q < 121 → Accessible compact q := extendReach range119 reach120
private theorem range121 : ∀ q, q < 122 → Accessible compact q := extendReach range120 reach121
private theorem range122 : ∀ q, q < 123 → Accessible compact q := extendReach range121 reach122
private theorem range123 : ∀ q, q < 124 → Accessible compact q := extendReach range122 reach123
private theorem range124 : ∀ q, q < 125 → Accessible compact q := extendReach range123 reach124
private theorem range125 : ∀ q, q < 126 → Accessible compact q := extendReach range124 reach125
private theorem range126 : ∀ q, q < 127 → Accessible compact q := extendReach range125 reach126
private theorem range127 : ∀ q, q < 128 → Accessible compact q := extendReach range126 reach127
private theorem range128 : ∀ q, q < 129 → Accessible compact q := extendReach range127 reach128
private theorem range129 : ∀ q, q < 130 → Accessible compact q := extendReach range128 reach129
private theorem range130 : ∀ q, q < 131 → Accessible compact q := extendReach range129 reach130
private theorem range131 : ∀ q, q < 132 → Accessible compact q := extendReach range130 reach131
private theorem range132 : ∀ q, q < 133 → Accessible compact q := extendReach range131 reach132
private theorem range133 : ∀ q, q < 134 → Accessible compact q := extendReach range132 reach133
private theorem range134 : ∀ q, q < 135 → Accessible compact q := extendReach range133 reach134
private theorem range135 : ∀ q, q < 136 → Accessible compact q := extendReach range134 reach135
private theorem range136 : ∀ q, q < 137 → Accessible compact q := extendReach range135 reach136
private theorem range137 : ∀ q, q < 138 → Accessible compact q := extendReach range136 reach137
private theorem range138 : ∀ q, q < 139 → Accessible compact q := extendReach range137 reach138
private theorem range139 : ∀ q, q < 140 → Accessible compact q := extendReach range138 reach139
private theorem range140 : ∀ q, q < 141 → Accessible compact q := extendReach range139 reach140
private theorem range141 : ∀ q, q < 142 → Accessible compact q := extendReach range140 reach141
private theorem range142 : ∀ q, q < 143 → Accessible compact q := extendReach range141 reach142
private theorem range143 : ∀ q, q < 144 → Accessible compact q := extendReach range142 reach143
private theorem range144 : ∀ q, q < 145 → Accessible compact q := extendReach range143 reach144
private theorem range145 : ∀ q, q < 146 → Accessible compact q := extendReach range144 reach145
private theorem range146 : ∀ q, q < 147 → Accessible compact q := extendReach range145 reach146
private theorem range147 : ∀ q, q < 148 → Accessible compact q := extendReach range146 reach147
private theorem range148 : ∀ q, q < 149 → Accessible compact q := extendReach range147 reach148
private theorem range149 : ∀ q, q < 150 → Accessible compact q := extendReach range148 reach149
private theorem range150 : ∀ q, q < 151 → Accessible compact q := extendReach range149 reach150
private theorem range151 : ∀ q, q < 152 → Accessible compact q := extendReach range150 reach151
private theorem range152 : ∀ q, q < 153 → Accessible compact q := extendReach range151 reach152
private theorem range153 : ∀ q, q < 154 → Accessible compact q := extendReach range152 reach153
private theorem range154 : ∀ q, q < 155 → Accessible compact q := extendReach range153 reach154
private theorem range155 : ∀ q, q < 156 → Accessible compact q := extendReach range154 reach155
private theorem range156 : ∀ q, q < 157 → Accessible compact q := extendReach range155 reach156
private theorem range157 : ∀ q, q < 158 → Accessible compact q := extendReach range156 reach157
private theorem range158 : ∀ q, q < 159 → Accessible compact q := extendReach range157 reach158
private theorem range159 : ∀ q, q < 160 → Accessible compact q := extendReach range158 reach159
private theorem range160 : ∀ q, q < 161 → Accessible compact q := extendReach range159 reach160
private theorem range161 : ∀ q, q < 162 → Accessible compact q := extendReach range160 reach161
private theorem range162 : ∀ q, q < 163 → Accessible compact q := extendReach range161 reach162
private theorem range163 : ∀ q, q < 164 → Accessible compact q := extendReach range162 reach163
private theorem range164 : ∀ q, q < 165 → Accessible compact q := extendReach range163 reach164
private theorem range165 : ∀ q, q < 166 → Accessible compact q := extendReach range164 reach165
private theorem range166 : ∀ q, q < 167 → Accessible compact q := extendReach range165 reach166
private theorem range167 : ∀ q, q < 168 → Accessible compact q := extendReach range166 reach167
private theorem range168 : ∀ q, q < 169 → Accessible compact q := extendReach range167 reach168
private theorem range169 : ∀ q, q < 170 → Accessible compact q := extendReach range168 reach169
private theorem range170 : ∀ q, q < 171 → Accessible compact q := extendReach range169 reach170
private theorem range171 : ∀ q, q < 172 → Accessible compact q := extendReach range170 reach171
private theorem range172 : ∀ q, q < 173 → Accessible compact q := extendReach range171 reach172
private theorem range173 : ∀ q, q < 174 → Accessible compact q := extendReach range172 reach173
private theorem range174 : ∀ q, q < 175 → Accessible compact q := extendReach range173 reach174
private theorem range175 : ∀ q, q < 176 → Accessible compact q := extendReach range174 reach175

theorem all_accessible (q : Nat) (h : q ≤ compact.states) : Accessible compact q :=
  range175 q (Nat.lt_succ_of_le h)

def byte (q b : Nat) :=
  (Published.machine.2 / 2^(10*(2*q+b)))%1024

private def agrees (q b : Nat) : Bool :=
  let i := compact.fetch q b
  let w := byte q b
  decide (i.next ≤ compact.states) && (i.next == w/4) &&
   (i.write.toNat == w%2) &&
   (decide (i.move = Move.right) == decide (w/2%2=1))

private theorem byRow : (List.range compact.states).all
    (fun q => agrees q 0 && agrees q 1) = true := by decide +kernel

theorem decode (q b : Nat) (hq : q < compact.states) (hb : b < 2) :
   let i := compact.fetch q b
   let w := byte q b
   i.next ≤ compact.states ∧ i.next = w/4 ∧ i.write.toNat = w%2 ∧
     (i.move = Move.right ↔ w/2%2=1) := by
  have g := List.all_eq_true.mp byRow q (List.mem_range.mpr hq)
  have u : agrees q b = true := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact (Bool.and_eq_true _ _ |>.mp g).1
    · exact (Bool.and_eq_true _ _ |>.mp g).2
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,decide_eq_decide] at u
  exact ⟨u.1.1.1,u.1.1.2,u.1.2,u.2⟩

def erase (s : Boot.Ray) : Config := ⟨s.q,s.left,s.right⟩

theorem advance (s : Boot.Ray) (hs : s.q ≤ compact.states) :
    erase (Published.step Published.machine s) = step compact (erase s) ∧
    (Published.step Published.machine s).q ≤ compact.states := by
  rcases (show s.q = compact.states ∨ s.q < compact.states by omega) with h|h
  · have c := h.trans states_eq
    have stop : ¬ (erase s).q < compact.states := by
      change ¬ s.q < _
      rw [h]
      exact Nat.lt_irrefl _
    rw [Published.step,ite_eq_left c, step, ite_eq_right stop]
    exact ⟨rfl,hs⟩
  · have z := decode s.q (s.right%2) h (Nat.mod_lt _ (by decide))
    dsimp only at z
    have ne : s.q ≠ Published.machine.1 := by rw [←states_eq]; exact Nat.ne_of_lt h
    rw [Published.step,ite_eq_right ne,step,ite_eq_left (show (erase s).q < compact.states from h)]
    simp only [erase]
    cases e : (compact.fetch s.q (s.right%2)).move with
    | right =>
      have dir := z.2.2.2.mp e
      unfold byte at dir
      simp only [ite_eq_left dir, z.2.1, z.2.2.1, byte]
      exact ⟨True.intro,z.2.1 ▸ z.1⟩
    | left =>
      have dir := mt z.2.2.2.mpr (by rw [e]; decide)
      unfold byte at dir
      simp only [ite_eq_right dir, z.2.1, z.2.2.1, byte]
      exact ⟨True.intro,z.2.1 ▸ z.1⟩

theorem same_run (t : Nat) (s : Boot.Ray) (h : s.q ≤ compact.states) :
    erase (Published.run Published.machine t s) = run compact t (erase s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Published.run,run,ih _ (advance s h).2,(advance s h).1]

theorem same_halt : Halts compact ⟨0,0,0⟩ ↔ Published.Halts Published.machine := by
  unfold Halts Published.Halts
  apply exists_congr
  intro k
  have h := congrArg Config.q (same_run k ⟨0,0,0,0⟩ (Nat.zero_le _))
  change (Published.run Published.machine k ⟨0,0,0,0⟩).q = (run compact k ⟨0,0,0⟩).q at h
  rw [h,states_eq]

#print axioms all_accessible
#print axioms same_halt
end NFCS.Binary
