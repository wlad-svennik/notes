import Numerical
import Serialize
namespace CheckWord
open CountUp Gate42
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
def symbol : Letter → Char
  | .a => 'A'
  | .b => 'B'
  | .c => 'C'
  | .z => 'Z'
  | .s => '*'
  | .i => '+'
  | .f => 'F'
def rows : List (List Letter) := [wK,wD,wL,wF,wG,wX,wS]
theorem ordered : rows.flatten = word := by rfl
theorem exact_text :
    String.ofList (rows.flatMap (fun l => l.map symbol ++ ['\n'])) =
    (include_str "word.txt") := by rfl
#print axioms ordered
#print axioms exact_text
#print axioms NFCS.Binary.render_exact
#print axioms CountingMachine.table_checked
end CheckWord
