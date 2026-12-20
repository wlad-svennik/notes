# Verification record

This directory documents the proof for the 143-state table. Lean 4.35.0 checked the development in stages. The machine proof and the tower construction share a pinned support library. The release script checks the support hashes before applying the tower and machine sources.

| Check | Record |
| --- | --- |
| Independent regeneration of all 286 rows, startup and register-controller checks | [reconstruction.log](reconstruction.log) |
| Equality of the printed postfix word with the Lean word | [CheckWord.log](CheckWord.log) |
| Clean 133-module build of the machine and algebra | [early143.log](early143.log) |
| Repeat of the short build through the release wrapper | [packaged-early143.log](packaged-early143.log) |
| Kernel replay of shared numerical modules and model construction | [base.log](base.log) and [bridges.log](bridges.log) |
| 453-module NF+CS endpoint | [Verified143.log](Verified143.log) |
| Finite uses of the Mahlo scheme and monotonicity of the levels | [FiniteLevels146.log](FiniteLevels146.log) |
| Kernel replay of each of the 35 additional modules | [transfer.log](transfer.log) |
| Combined 488-module endpoint | [FiniteMahlo143.log](FiniteMahlo143.log) |
| Machine digest and source comparison | [sources.log](sources.log) |

The [final build log](../replay.log) starts with the successful retry of TowerCantorDefs after the operating system killed one process during a parallel build. It records the last stages of the incremental build, the source audits and the kernel checks on the endpoints. In the build summaries, “failed 0 of 488” means that all 488 modules in the dependency closure succeeded, including previously compiled dependencies. The table and word equality proofs use no axioms. The combined theorem uses only propext, Classical.choice and Quot.sound.

The short build was repeated from a clean output directory. The full build used a separately prepared cache of the pinned Mathlib dependencies. The released files reproduce the sources and module settings used for that build. The support package retains the Foundation license. Its manifests pin Foundation at `fbcfee52cb4a892087fa978366282a9ebd844f29` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.
