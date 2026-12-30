module
public import TenMachines.Timing
public import TenMachines.Classic.NF130
public import TenMachines.Classic.AxCount136
public import TenMachines.Classic.CS143
public import TenMachines.Classic.PA140
public import TenMachines.Classic.Z2_139
public import TenMachines.Classic.Z2_141
public import TenMachines.Classic.ZF143
public import TenMachines.Classic.ZF145
public import TenMachines.Classic.Z147
public import TenMachines.Classic.Z150

@[expose] public section
namespace TenMachines

theorem all_equivalent :
    (NFCS.Binary.Halts NF130.revisedTable ⟨0,0,0⟩ ↔ NFCS.Binary.Halts NF130.originalTable ⟨0,0,0⟩) ∧
    (NFCS.Binary.Halts AxCount136.revisedTable ⟨0,0,0⟩ ↔ NFCS.Binary.Halts AxCount136.originalTable ⟨0,0,0⟩) ∧
    (NFCS.Binary.Halts CS143.revisedTable ⟨0,0,0⟩ ↔ NFCS.Binary.Halts CS143.originalTable ⟨0,0,0⟩) ∧
    (NFCS.Binary.Halts PA140.revisedTable ⟨0,0,0⟩ ↔ NFCS.Binary.Halts PA140.originalTable ⟨0,0,0⟩) ∧
    (NFCS.Binary.Halts Z2_139.revisedTable ⟨0,0,0⟩ ↔ NFCS.Binary.Halts Z2_139.originalTable ⟨0,0,0⟩) ∧
    (NFCS.Binary.Halts Z2_141.revisedTable ⟨0,0,0⟩ ↔ NFCS.Binary.Halts Z2_141.originalTable ⟨0,0,0⟩) ∧
    (NFCS.Binary.Halts ZF143.revisedTable ⟨0,0,0⟩ ↔ NFCS.Binary.Halts ZF143.originalTable ⟨0,0,0⟩) ∧
    (NFCS.Binary.Halts ZF145.revisedTable ⟨0,0,0⟩ ↔ NFCS.Binary.Halts ZF145.originalTable ⟨0,0,0⟩) ∧
    (NFCS.Binary.Halts Z147.revisedTable ⟨0,0,0⟩ ↔ NFCS.Binary.Halts Z147.originalTable ⟨0,0,0⟩) ∧
    (NFCS.Binary.Halts Z150.revisedTable ⟨0,0,0⟩ ↔ NFCS.Binary.Halts Z150.originalTable ⟨0,0,0⟩) :=
  ⟨NF130.classic_iff,
   AxCount136.classic_iff,
   CS143.classic_iff,
   PA140.classic_iff,
   Z2_139.classic_iff,
   Z2_141.classic_iff,
   ZF143.classic_iff,
   ZF145.classic_iff,
   Z147.classic_iff,
   Z150.classic_iff⟩

theorem same_outputs (P : OpenTuring.Machine.Packed.Configuration → Prop) :
    (OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step NF130.revised) OpenTuring.Machine.Packed.blank P ↔
     OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step NF130.original) OpenTuring.Machine.Packed.blank P) ∧
    (OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step AxCount136.revised) OpenTuring.Machine.Packed.blank P ↔
     OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step AxCount136.original) OpenTuring.Machine.Packed.blank P) ∧
    (OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step CS143.revised) OpenTuring.Machine.Packed.blank P ↔
     OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step CS143.original) OpenTuring.Machine.Packed.blank P) ∧
    (OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step PA140.revised) OpenTuring.Machine.Packed.blank P ↔
     OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step PA140.original) OpenTuring.Machine.Packed.blank P) ∧
    (OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step Z2_139.revised) OpenTuring.Machine.Packed.blank P ↔
     OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step Z2_139.original) OpenTuring.Machine.Packed.blank P) ∧
    (OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step Z2_141.revised) OpenTuring.Machine.Packed.blank P ↔
     OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step Z2_141.original) OpenTuring.Machine.Packed.blank P) ∧
    (OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step ZF143.revised) OpenTuring.Machine.Packed.blank P ↔
     OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step ZF143.original) OpenTuring.Machine.Packed.blank P) ∧
    (OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step ZF145.revised) OpenTuring.Machine.Packed.blank P ↔
     OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step ZF145.original) OpenTuring.Machine.Packed.blank P) ∧
    (OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step Z147.revised) OpenTuring.Machine.Packed.blank P ↔
     OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step Z147.original) OpenTuring.Machine.Packed.blank P) ∧
    (OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step Z150.revised) OpenTuring.Machine.Packed.blank P ↔
     OpenTuring.PartialRun.HaltsWith (OpenTuring.Machine.Packed.step Z150.original) OpenTuring.Machine.Packed.blank P) :=
  ⟨terminal_iff NF130.conditions P,
   terminal_iff AxCount136.conditions P,
   terminal_iff CS143.conditions P,
   terminal_iff PA140.conditions P,
   terminal_iff Z2_139.conditions P,
   terminal_iff Z2_141.conditions P,
   terminal_iff ZF143.conditions P,
   terminal_iff ZF145.conditions P,
   terminal_iff Z147.conditions P,
   terminal_iff Z150.conditions P⟩

end TenMachines
