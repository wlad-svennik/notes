# NF + Cantorian Sets in 147 states

R. Gutin · 18 December 2026

The designated table is [proof/machine.tm](proof/machine.tm). Start in state 0 on an entirely blank two-way infinite tape. The 147 working states are numbered 0 through 146. State 147 is the separate halt label. Each line contains the current state, read bit, write bit, direction and next state. The only transition into halt is `44 0 0 L 147`.

The [main theorem](proof/Fast147.lean), `NFCS.fast147_checked`, proves the following equivalences for this file.

- The machine halts if and only if first-order NF plus the Axiom of Cantorian Sets derives falsum.
- It runs forever if and only if that theory is syntactically consistent.

The axiom says that every Cantorian set is strongly Cantorian. In Lean, `𝗡𝗙𝗔` is definitionally `𝗡𝗙 ∪ {Axiom.cantorianSets}`, as checked in `exact_nfcs_target`. The result leaves the consistency question open. The state count is an upper bound.

The [finite Mahlo transfer](proof/FiniteMahlo147.lean) is also verified for both tables. It identifies blank-tape halting with a contradiction at some finite Mahlo level over ZFC.

## The two verified tables

| Table | Startup to state 127 at cell −10 | Theorem | Record |
|---|---:|---|---|
| [Fast](proof/machine.tm) | 429,674 steps | [NFCS.fast147_checked](proof/Fast147.lean) | [Fast replay](checks/fast-endpoint.txt) |
| [Earlier](earlier/machine.tm) | 431,118 steps | [NFCS.earlier147_checked](earlier/Earlier147.lean) | [Earlier replay](checks/earlier-endpoint.txt) |

Both start at cell 0 with every symbol zero. Both startup proofs end with the same tape, head position and state. The startup counts refer only to reaching that configuration. The halting equivalences quantify over arbitrarily long runs.

| File | SHA-256 |
|---|---|
| proof/machine.tm | `a5ed904d3403f064c4c2528d5640a23fab645bcca30fe1e98c883fa80b857980` |
| earlier/machine.tm | `3a1c9b19b23dd49f0f92a6bb42d188bf929d089aaf5617af85c6e41bbf7f04ca` |

## Finite Mahlo transfer

For each of the two 147-state tables, let `H` be halting from a blank tape. Let `T(n)` be ZFC plus the single sentence “there is an n-Mahlo cardinal”. Lean checks

- `H ↔ (ZFCM ⊢ ⊥) ↔ ∃ n, T(n) ⊢ ⊥`.
- `¬H ↔ Con(ZFCM) ↔ ∀ n, Con(T(n))`.

Here `ZFCM` denotes ZFC together with the whole scheme, one sentence for each natural number n. The formal definition is `𝗭𝗙𝗖 ∪ Set.range Axiom.mahlo`. At level 0 the witness is an inaccessible cardinal. At level n+1 it is inaccessible and each closed unbounded subset contains an n-Mahlo cardinal. The statements allow the witnesses to vary with n. No particular n is singled out. The equivalences leave consistency open.

| Table | Theorem | Lean record | Source hashes |
|---|---|---|---|
| [Fast](proof/machine.tm) | [NFCS.fast147_finite_mahlo](proof/FiniteMahlo147.lean) | [Fast verification](checks/fast-finite-endpoint.txt) | [Fast manifest](checks/fast-finite-closure.sha256) |
| [Earlier](earlier/machine.tm) | [NFCS.earlier147_finite_mahlo](earlier/FiniteMahlo147.lean) | [Earlier verification](checks/earlier-finite-endpoint.txt) | [Earlier manifest](checks/earlier-finite-closure.sha256) |

### Why the two directions hold

The following module names refer to the `NF_CS_Full_Lean/lean` directory inside the [dependency archive](NF_CS_Full_Lean.zip).

1. `CantorMahlo.lean` proves `consistent_zfcm_of_consistent_nfa` by an interpretation of the Mahlo scheme in NF with Cantorian Sets.
2. In the reverse direction, `UltraSet.lean` starts with witnesses κₙ for each n. For fixed k, every κₙ with n ≥ k is k-Mahlo. In the ultrapower their equivalence class is k-Mahlo for each standard k. This supplies the common witness in a new model. `ZFAutData.lean` supplies the automorphism construction. `NFUIAConsistent.lean` derives consistency of NFU with Infinity and Cantorian Sets, and uses `NFUCantorInterp.lean` to derive consistency of NF with Cantorian Sets.
3. [Mahlo.lean](proof/Mahlo.lean) and [EndToEnd.lean](proof/EndToEnd.lean) apply this equivalence to the machine. [FiniteLevels147.lean](proof/FiniteLevels147.lean) proves that any sentence provable from the full scheme is provable at some single level. A proof uses finitely many axioms. Choose the largest Mahlo index used, or 0 for a proof using no such axiom. Downward closure justifies each smaller index. The converse is inclusion. Applying this to falsum gives the first equivalence above.

### Replay the finite-level theorems

Use the same installation as for the first-order verification. Both commands check the complete machine, the scheme and the quantifiers over individual finite levels.

```sh
python3 -B reproduce.py --target FiniteMahlo147 --out fast-mahlo --jobs 3
python3 -B reproduce.py --earlier --target FiniteMahlo147 --out earlier-mahlo --jobs 3
```

Each theorem has an import closure of 502 local Lean modules. This comprises the 465 modules for NF+CS, 35 for the scheme transfer and two for the finite-level statements. Of the 37 additional modules, [34 are common](checks/common-mahlo.txt) with identical sources and import closures. The three additional modules that depend on the table were built and replayed separately for each table. The [35-module replay](checks/mahlo-modules.txt) records the individual checks for the fast table. Each final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Both literal file equalities use no axioms.

## What Lean checks for NF+CS

1. [Classic.lean](proof/Classic.lean) parses the literal table, verifies all 294 rows, checks the state count and proves graph accessibility for every label. Graph paths allow arbitrary read bits. They do not establish that a particular blank-tape computation visits every state.
2. [File147.lean](proof/File147.lean) serializes the parsed table as characters. `NFCS.Binary.render_exact` closes by reflexivity against the full file, including whitespace. [Published.lean](proof/Published.lean) separately reads the file into packed instructions. Both file equalities have empty axiom inventories.
3. [Startup.lean](proof/Startup.lean) composes exact kernel-checked runs. [Audit147.lean](proof/Audit147.lean) rules out an earlier halt. [Physical.lean](proof/Physical.lean) and [Numerical.lean](proof/Numerical.lean) connect the machine to the 2,217-instruction controller and the modified seven-row calculus.
4. [Gate42.lean](proof/Gate42.lean) uses the separator witness `E 1 (I b c)` and the Cantorian witness `E a 0`. [Equivalence.lean](proof/Equivalence.lean) proves both translations of derivability of code 2 against the original calculus. [Transfer.lean](proof/Transfer.lean) links this to the table. The [reference check](checks/calculus.py) compares the original 22 source modules with their recorded hashes after restoring the old namespace.
5. [FullH.lean](proof/FullH.lean) separately proves the two directions between `Gate42.Generated 2` and first-order refutability. [Standard.lean](proof/Standard.lean) transfers these to the exact binary machine and derives the consistency equivalence.
6. The first-order endpoint for each table uses only `propext`, `Classical.choice` and `Quot.sound`. This inventory is computed by Lean. The finite Python checks supplement the proofs.

## Replay

Use Lean 4.35.0 and Python 3.11 or later. Run from this directory with `lean`, `leanchecker` and, for the first-order proof, `lake` on PATH. Each invocation uses a new output directory. The fast and earlier sources use the same internal module names, so keep their build directories separate.

For the shorter proof through the original calculus, no additional Lean libraries or network access are required after installing Lean.

```sh
sha256sum -c SHA256SUMS
python3 -B reproduce.py --target Core147 --out fast-core --jobs 3
python3 -B reproduce.py --earlier --target Core147 --out earlier-core --jobs 3
```

For the two first-order proofs, Lake obtains the pinned Mathlib dependencies on the first run. A prepared `LEAN_PATH` with the matching packages can be used by adding `--prepared`. The source archive includes a larger collection of older machines and proofs. The runner builds only the requested import closure.

```sh
python3 -B reproduce.py --out fast-full --jobs 3
python3 -B reproduce.py --earlier --out earlier-full --jobs 3
```

The shorter release checks can be repeated independently.

```sh
python3 -B checks/calculus.py
python3 -B checks/rows.py
python3 -B proof/standalone.py
python3 -B earlier/standalone.py
python3 -B proof/sensitivity.py
python3 -B checks/check_modules.py fast-core/NF_CS_Full_Lean 2
python3 -B checks/check_modules.py earlier-core/NF_CS_Full_Lean 2
```

## Verification records

Each original NF+CS theorem has a closure of 465 local Lean modules plus the pinned dependencies. Both 134-module Transfer builds ran independently from source. Each module also passed an individual `leanchecker` replay for each table. The first-order builds shared [325 machine-independent modules](checks/common.txt) with identical sources and import closures. The machine-dependent proofs, including both applications of the interpretation, were checked separately. The clean replay commands above rebuild each closure from source. The logs record the final theorems and axiom inventories.

- [Fast module replay](checks/modules.txt) and [earlier module replay](checks/earlier-modules.txt)
- [Fast core theorem](checks/fast-core.txt) and [earlier core theorem](checks/earlier-core.txt)
- [Fast source hashes](checks/fast-closure.sha256) and [earlier source hashes](checks/earlier-closure.sha256), relative to the extracted `NF_CS_Full_Lean/lean` directory
- [Fast finite checks](checks/finite.json), [earlier finite checks](checks/earlier-finite.json) and [882 rejected single-transition mutations](checks/sensitivity.txt)

The construction is by R. Gutin. The companion NF paper is by R. Gutin and E. Glazer. The bundled dependency sources retain their upstream attribution.

[The additional clean replay](checks/clean-core.txt) rebuilt the fast Core147 theorem from scratch. All 137 compiled modules matched the ones in the primary build byte for byte.
