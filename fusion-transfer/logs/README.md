# Verification logs

Each build uses Lean 4.35.0. The machine log records the two input hashes, a digest of the generated source manifest, the clean kernel build, the theorem dependencies, the second kernel pass and two mutation tests. The model log records the interpretation and theorem audit. All model and audit modules were replayed with `leanchecker`. The LT entry contains the audit of the numerical search and sequent theorem only.

| Machine | Lean modules | Machine modules replayed again | Model and audit modules | Axiom reports in model log |
|---|---:|---:|---:|---:|
| [PA139](PA139.log) | 106 | 106 | [21](PA139-model.log) | 61 |
| [Z2_138](Z2_138.log) | 105 | 105 | [20](Z2_138-model.log) | 38 |
| [ZF142](ZF142.log) | 107 | 107 | [28](ZF142-model.log) | 47 |
| [LT161](LT161.log) | 113 | 10 | [1](LT161-model.log) | 3 |
| [SOLO172](SOLO172.log) | 119 | 10 | [12](SOLO172-model.log) | 52 |
| [Z149](Z149.log) | 111 | 10 | [30](Z149-model.log) | 58 |
| [Z2_140](Z2_140.log) | 106 | 10 | [21](Z2_140-model.log) | 59 |
| [ZF144](ZF144.log) | 108 | 10 | [28](ZF144-model.log) | 68 |
| Total | 875 | 368 | 161 | 386 |

The ZF142 count combines the [initial pass](ZF142.log) and the [remaining 97 modules](ZF142-replay.log). For PA139, Z2_138 and ZF142, `FULL_REPLAY=1` reproduces the full coverage in one build. For the other five cases, the default second pass checks ten machine modules after the clean build. The initial kernel build checks all modules in every case.

The [table reconstruction](transfer.log) and [independent controller and startup checks](crosscheck.log) use different instruction representations. The separate [Z147 rejection](rejected.log) covers the failed direct transfer. The model logs abbreviate absolute paths to build directories. The ordering of concurrent compilation messages may vary.
