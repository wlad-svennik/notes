module
public import TenMachines.Tables.NF130
public meta import TenMachines.Tables.NF130
public import TenMachines.Tables.AxCount136
public meta import TenMachines.Tables.AxCount136
public import TenMachines.Tables.CS143
public meta import TenMachines.Tables.CS143
public import OpenTuring.Verification.PackedReplay

@[expose] public section
namespace TenMachines.Scanner
open OpenTuring.Machine.Packed OpenTuring.PartialRun
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def six : Machine ⟨8⟩ := Machine.ofLiteral ⟨8⟩ 6
  33775309828379016875324828325776389

def test01 (q : Nat) : Configuration := ⟨q,31,5437639050133503⟩
def goal01 (q : Nat) : Configuration := ⟨q,17592186044288,9891⟩
def test02 (q : Nat) : Configuration := ⟨q,31,5438047072026623⟩
def goal02 (q : Nat) : Configuration := ⟨q,17592186044413,9891⟩
def test03 (q : Nat) : Configuration := ⟨q,31,5437717433286655⟩
def goal03 (q : Nat) : Configuration := ⟨q,17592186044004,9891⟩
def test04 (q : Nat) : Configuration := ⟨q,31,5437712064577535⟩
def goal04 (q : Nat) : Configuration := ⟨q,17592186044356,9891⟩
def test05 (q : Nat) : Configuration := ⟨q,31,5437727365398527⟩
def goal05 (q : Nat) : Configuration := ⟨q,17592186042580,9891⟩
def test06 (q : Nat) : Configuration := ⟨q,31,5437710990835711⟩
def goal06 (q : Nat) : Configuration := ⟨q,17592186044100,9891⟩
def test07 (q : Nat) : Configuration := ⟨q,31,5437723238203391⟩
def goal07 (q : Nat) : Configuration := ⟨q,17592186031252,9891⟩
def test08 (q : Nat) : Configuration := ⟨q,31,5437663746195455⟩
def goal08 (q : Nat) : Configuration := ⟨q,17592186044080,9891⟩
def test09 (q : Nat) : Configuration := ⟨q,31,5437694347837439⟩
def goal09 (q : Nat) : Configuration := ⟨q,17592186043864,9891⟩
def test10 (q : Nat) : Configuration := ⟨q,31,5437708843352063⟩
def goal10 (q : Nat) : Configuration := ⟨q,17592186043972,9891⟩
def test11 (q : Nat) : Configuration := ⟨q,31,5437723758297087⟩
def goal11 (q : Nat) : Configuration := ⟨q,17592186015380,9891⟩
def test12 (q : Nat) : Configuration := ⟨q,31,5437663209324543⟩
def goal12 (q : Nat) : Configuration := ⟨q,17592186043568,9891⟩
def test13 (q : Nat) : Configuration := ⟨q,31,5437693810966527⟩
def goal13 (q : Nat) : Configuration := ⟨q,17592186044120,9891⟩
def test14 (q : Nat) : Configuration := ⟨q,31,5437723405975551⟩
def goal14 (q : Nat) : Configuration := ⟨q,17592186036884,9891⟩

theorem NF130_01 :
    advance (step (NF130.original)) (test01 25) 73 = some (goal01 127) := by
  replay_segment 128 balanced

theorem NF130_02 :
    advance (step (NF130.original)) (test02 25) 61 = some (goal02 127) := by
  replay_segment 128 balanced

theorem NF130_03 :
    advance (step (NF130.original)) (test03 25) 79 = some (goal03 127) := by
  replay_segment 128 balanced

theorem NF130_04 :
    advance (step (NF130.original)) (test04 25) 67 = some (goal04 127) := by
  replay_segment 128 balanced

theorem NF130_05 :
    advance (step (NF130.original)) (test05 25) 79 = some (goal05 127) := by
  replay_segment 128 balanced

theorem NF130_06 :
    advance (step (NF130.original)) (test06 25) 67 = some (goal06 127) := by
  replay_segment 128 balanced

theorem NF130_07 :
    advance (step (NF130.original)) (test07 25) 85 = some (goal07 127) := by
  replay_segment 128 balanced

theorem NF130_08 :
    advance (step (NF130.original)) (test08 25) 67 = some (goal08 127) := by
  replay_segment 128 balanced

theorem NF130_09 :
    advance (step (NF130.original)) (test09 25) 73 = some (goal09 127) := by
  replay_segment 128 balanced

theorem NF130_10 :
    advance (step (NF130.original)) (test10 25) 73 = some (goal10 127) := by
  replay_segment 128 balanced

theorem NF130_11 :
    advance (step (NF130.original)) (test11 25) 85 = some (goal11 127) := by
  replay_segment 128 balanced

theorem NF130_12 :
    advance (step (NF130.original)) (test12 25) 73 = some (goal12 127) := by
  replay_segment 128 balanced

theorem NF130_13 :
    advance (step (NF130.original)) (test13 25) 73 = some (goal13 127) := by
  replay_segment 128 balanced

theorem NF130_14 :
    advance (step (NF130.original)) (test14 25) 73 = some (goal14 127) := by
  replay_segment 128 balanced

theorem AxCount136_01 :
    advance (step (AxCount136.original)) (test01 25) 73 = some (goal01 127) := by
  replay_segment 128 balanced

theorem AxCount136_02 :
    advance (step (AxCount136.original)) (test02 25) 61 = some (goal02 127) := by
  replay_segment 128 balanced

theorem AxCount136_03 :
    advance (step (AxCount136.original)) (test03 25) 79 = some (goal03 127) := by
  replay_segment 128 balanced

theorem AxCount136_04 :
    advance (step (AxCount136.original)) (test04 25) 67 = some (goal04 127) := by
  replay_segment 128 balanced

theorem AxCount136_05 :
    advance (step (AxCount136.original)) (test05 25) 79 = some (goal05 127) := by
  replay_segment 128 balanced

theorem AxCount136_06 :
    advance (step (AxCount136.original)) (test06 25) 67 = some (goal06 127) := by
  replay_segment 128 balanced

theorem AxCount136_07 :
    advance (step (AxCount136.original)) (test07 25) 85 = some (goal07 127) := by
  replay_segment 128 balanced

theorem AxCount136_08 :
    advance (step (AxCount136.original)) (test08 25) 67 = some (goal08 127) := by
  replay_segment 128 balanced

theorem AxCount136_09 :
    advance (step (AxCount136.original)) (test09 25) 73 = some (goal09 127) := by
  replay_segment 128 balanced

theorem AxCount136_10 :
    advance (step (AxCount136.original)) (test10 25) 73 = some (goal10 127) := by
  replay_segment 128 balanced

theorem AxCount136_11 :
    advance (step (AxCount136.original)) (test11 25) 85 = some (goal11 127) := by
  replay_segment 128 balanced

theorem AxCount136_12 :
    advance (step (AxCount136.original)) (test12 25) 73 = some (goal12 127) := by
  replay_segment 128 balanced

theorem AxCount136_13 :
    advance (step (AxCount136.original)) (test13 25) 73 = some (goal13 127) := by
  replay_segment 128 balanced

theorem AxCount136_14 :
    advance (step (AxCount136.original)) (test14 25) 73 = some (goal14 127) := by
  replay_segment 128 balanced

theorem CS143_01 :
    advance (step (CS143.original)) (test01 25) 73 = some (goal01 127) := by
  replay_segment 128 balanced

theorem CS143_02 :
    advance (step (CS143.original)) (test02 25) 61 = some (goal02 127) := by
  replay_segment 128 balanced

theorem CS143_03 :
    advance (step (CS143.original)) (test03 25) 79 = some (goal03 127) := by
  replay_segment 128 balanced

theorem CS143_04 :
    advance (step (CS143.original)) (test04 25) 67 = some (goal04 127) := by
  replay_segment 128 balanced

theorem CS143_05 :
    advance (step (CS143.original)) (test05 25) 79 = some (goal05 127) := by
  replay_segment 128 balanced

theorem CS143_06 :
    advance (step (CS143.original)) (test06 25) 67 = some (goal06 127) := by
  replay_segment 128 balanced

theorem CS143_07 :
    advance (step (CS143.original)) (test07 25) 85 = some (goal07 127) := by
  replay_segment 128 balanced

theorem CS143_08 :
    advance (step (CS143.original)) (test08 25) 67 = some (goal08 127) := by
  replay_segment 128 balanced

theorem CS143_09 :
    advance (step (CS143.original)) (test09 25) 73 = some (goal09 127) := by
  replay_segment 128 balanced

theorem CS143_10 :
    advance (step (CS143.original)) (test10 25) 73 = some (goal10 127) := by
  replay_segment 128 balanced

theorem CS143_11 :
    advance (step (CS143.original)) (test11 25) 85 = some (goal11 127) := by
  replay_segment 128 balanced

theorem CS143_12 :
    advance (step (CS143.original)) (test12 25) 73 = some (goal12 127) := by
  replay_segment 128 balanced

theorem CS143_13 :
    advance (step (CS143.original)) (test13 25) 73 = some (goal13 127) := by
  replay_segment 128 balanced

theorem CS143_14 :
    advance (step (CS143.original)) (test14 25) 73 = some (goal14 127) := by
  replay_segment 128 balanced

theorem six_01 :
    advance (step six) (test01 0) 57 = some (goal01 6) := by
  replay_segment 128 balanced

theorem six_02 :
    advance (step six) (test02 0) 53 = some (goal02 6) := by
  replay_segment 128 balanced

theorem six_03 :
    advance (step six) (test03 0) 65 = some (goal03 6) := by
  replay_segment 128 balanced

theorem six_04 :
    advance (step six) (test04 0) 53 = some (goal04 6) := by
  replay_segment 128 balanced

theorem six_05 :
    advance (step six) (test05 0) 57 = some (goal05 6) := by
  replay_segment 128 balanced

theorem six_06 :
    advance (step six) (test06 0) 53 = some (goal06 6) := by
  replay_segment 128 balanced

theorem six_07 :
    advance (step six) (test07 0) 69 = some (goal07 6) := by
  replay_segment 128 balanced

theorem six_08 :
    advance (step six) (test08 0) 55 = some (goal08 6) := by
  replay_segment 128 balanced

theorem six_09 :
    advance (step six) (test09 0) 53 = some (goal09 6) := by
  replay_segment 128 balanced

theorem six_10 :
    advance (step six) (test10 0) 57 = some (goal10 6) := by
  replay_segment 128 balanced

theorem six_11 :
    advance (step six) (test11 0) 61 = some (goal11 6) := by
  replay_segment 128 balanced

theorem six_12 :
    advance (step six) (test12 0) 59 = some (goal12 6) := by
  replay_segment 128 balanced

theorem six_13 :
    advance (step six) (test13 0) 53 = some (goal13 6) := by
  replay_segment 128 balanced

theorem six_14 :
    advance (step six) (test14 0) 38 = some (⟨6,536870911,324113571⟩) := by
  replay_segment 128 balanced

theorem six_misses : (⟨6,536870911,324113571⟩ : Configuration) ≠ goal14 6 := by decide

end TenMachines.Scanner
