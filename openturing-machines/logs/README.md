# Verification record

- `builds.log` combines the initial successful builds for ten row checks, ten array adapters, and ten paired startup replays. Module times depend on CPU sharing.
- `full.log` is a successful run of `bash verify.sh all` using the resulting Lake cache. It verifies the input regeneration, builds the aggregate target, checks the axiom report and replays selected modules with Lean's kernel.
- `axioms.log` contains the 192 declaration reports. The twenty startup theorems and all 56 scanner replays are axiom-free.
- `python.log`, `nf.log`, `all.log`, `scanner.log`, `common.log` and `selected.log` record subsets of those checks.

A separate run of Lean 4.36.0's command-line `leanchecker` crashed when asked to replay the packed-machine module with its descendants as a group. The reproducible check runs the parent through the same checker's `replayFromImports` function in [Single.lean](../Single.lean) and the two child modules in separate invocations. All three passed. The regular Lake build and the declaration audit also passed.
