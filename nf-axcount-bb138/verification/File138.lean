import Literal138

namespace AxCount138
open NFCS.Binary

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

private def digit (n : Nat) : Char := Char.ofNat (48 + n)
private def decimal (n : Nat) : List Char :=
  if n < 10 then [digit n]
  else if n < 100 then [digit (n/10),digit (n%10)]
  else [digit (n/100),digit (n/10%10),digit (n%10)]

def rowChars (t : Table) (j : Nat) : List Char :=
  let i := t.fetch (j / 2) (j % 2)
  decimal (j / 2) ++ [' ', digit (j % 2), ' ', digit i.write.toNat, ' ',
   (match i.move with | .right => 'R' | .left => 'L'), ' '] ++ decimal i.next ++ ['\n']

def render (t : Table) : String :=
  String.ofList ((List.range (2*t.states)).flatMap (rowChars t))

/-- The kernel compares the serialized transition table with the complete
    input string, including its whitespace and final line terminator. -/
theorem render_exact : render literal = (include_str "../NF_AxCount_138_Optimized.tm") := by
  rfl

#print axioms render_exact
end AxCount138
