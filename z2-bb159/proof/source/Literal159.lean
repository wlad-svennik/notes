import Certificate159
namespace Z159
open NFCS.Binary

def digit (i : Nat) := Char.ofNat (48 + i)
def decimal3 (n : Nat) : List Char :=
  (if n ≥ 100 then [digit (n / 100)] else []) ++
  (if n ≥ 10 then [digit ((n / 10) % 10)] else []) ++ [digit (n % 10)]

def printRow (t : Table) (j : Nat) : List Char :=
  let i := t.fetch (j / 2) (j % 2)
  decimal3 (j / 2) ++ [' ',digit (j % 2),' ',digit i.write.toNat,' ',
    (if i.move = .left then 'L' else 'R'),' '] ++ decimal3 i.next ++ ['\n']

def spelling (t : Table) : List Char :=
  (List.range t.rows.size).flatMap (printRow t)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 32000 in
theorem roundtrip : String.ofList (spelling compact) = (include_str "machine.tm") := by
  rfl

#print axioms roundtrip
end Z159
