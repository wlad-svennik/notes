# NF + Cantorian Sets in 143 working states

R. Gutin · 20 December 2026

The [binary machine](machine.tm) halts from the blank tape if and only if first-order NF plus the full Axiom of Cantorian Sets proves a contradiction. The combined Lean theorem [`Fiber.verified143`](proof/FiniteMahlo143.lean) also gives the finite-Mahlo transfer.

For each natural number $n$, let $T_n$ be ZFC plus the existence of an $n$-Mahlo cardinal. Level zero means an inaccessible cardinal. Then

$$
M_{143}\downarrow \iff (\mathrm{NF}+\mathrm{CS} \vdash \bot)
  \iff \exists n\in\mathbb N\; (T_n \vdash \bot),
$$

$$
M_{143}\uparrow \iff \operatorname{Con}(\mathrm{NF}+\mathrm{CS})
  \iff \forall n\in\mathbb N\; \operatorname{Con}(T_n).
$$

The index is external. A proof uses only finitely many axioms of the scheme, so one finite level suffices for any particular refutation. The result leaves the actual outcome of the run open.

[Proof and calculus](Proof.md) · [NF+CS theorem](proof/Verified143.lean) · [Finite levels](proof/FiniteLevels146.lean) · [Verification log](replay.log)

## The state saving

| Quantity | [Previous machine](https://github.com/wlad-svennik/notes/tree/a20104a66b006431acc67c532238098d4d30ce37/nf-fiber-bb144) | This machine |
| --- | ---: | ---: |
| Postfix symbols | 141 | 140 |
| Register instructions | 2,022 | 2,051 |
| Working states outside the decoder | 93 | 93 |
| Decoder states | 51 | 50 |
| Working states | 144 | **143** |

Each selector $s$ needs one Skolem reader $w$. The sample is stored at $wJ$. The separator for extensionality has a separate address. The two rules share a repeated part of the [postfix word](word.txt), saving a decoder state. The [layout](layout.txt) records the grouping and transitions.

## Machine convention

Start in state 0 on a two-way infinite all-zero tape. Each of the 286 lines gives the current state, read bit, written bit, move and next state. Labels 0 through 142 are working states. State 44 reading 0 has the only transition to the halt label 143. Lean verifies that every state is accessible in the transition graph. This is a graph property and makes no assertion about which states the blank run visits.

[Classic.lean](proof/Classic.lean) and [Published.lean](proof/Published.lean) parse the table into two representations and establish agreement. [Serialize.lean](proof/Serialize.lean) proves that rendering the table recovers the entire input string including the final newline. The SHA-256 of both machine files is

```
d8c652ec52a2a6030987d19c4077db031afb911451ddb32a8503a4edb5c4f745
```

## Replay

Use Python 3.11 or later, Lean 4.35.0, Lake and leanchecker. From this directory run

```sh
sha256sum -c SHA256SUMS
python3 -B reconstruct.py
python3 -B reproduce.py --target FiniteMahlo143 --jobs 1 --out build-full
```

Reconstruction regenerates the table from [reference144.tm](reference144.tm), the word and the layout. The proof checks the resulting table directly and assumes no theorem about the previous machine. The full build checks 488 modules. It can take hours and requires access to the pinned Mathlib dependencies. If those are already on `LEAN_PATH`, add `--prepared`. Use a fresh output directory for each run.

For the direct NF+CS theorem, use `--target Verified143`. For the 133-module machine and algebra proof using only the Lean distribution and Python, run

```sh
python3 -B reproduce.py --target Early143 --jobs 2 --out build-early
```

The [support archive](NF_CS_Full_Lean.zip) contains Foundation, the upstream NF interpretation and pinned Lake manifests. The script verifies both manifests, installs the eight [tower modules](tower/) and overlays the [machine proof](proof/). Some reusable lemmas retain historical state counts in their names. The [verification notes](verification/README.md) describe the checks on this release.

The machine construction is by R. Gutin. The companion work on NF and NFU is by R. Gutin and E. Glazer. The construction and verification used AI assistance.
