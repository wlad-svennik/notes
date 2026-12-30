# NF + Cantorian Sets in 142 working states

R. Gutin · 30 December 2026

The [binary Turing machine](machine.tm) halts on a blank tape if and only if first-order NF plus the Axiom of Cantorian Sets proves a contradiction.

$$
M_{142}\downarrow \iff \mathrm{NF}+\mathrm{CS} \vdash \bot .
$$

The main Lean theorem is [`Fiber.file142`](proof/Verified142.lean). It combines the exact file round trip, 142 working states, valid rows, one halt edge, transition-graph accessibility and the two logical equivalences. The theorem leaves the actual outcome of the run open.

[Table](machine.tm) · [Proof of the reset argument](Reset.md) · [Verification log](replay.log) · [Previous 143-state release](../nf-fiber-bb143/)

## Machine convention

Start in state 0 on a doubly infinite tape of zeros. Each line gives the state, symbol read, symbol written, move and destination. The working states are 0 through 141. The separate halt label is 142. The only halting transition is `44 0 0 L 142`. Accessibility permits arbitrary read bits along paths in the transition graph. It makes no claim that the particular blank-tape run visits every state.

The SHA-256 digest of the table is `7769807d05aa9a287212a9b75adcd5185a66535e0dd55b98cbbd44c857a32c70`.

## What changed

The [seven rows](word.txt) still have 140 postfix symbols. The new comparison reuses the failed cache test to drain the parameter. The empty-stack reset omits the old loop that cleared T. This second change alters which scripts occur at individual epochs. [Coverage](proof/Late133.lean) proves that every finite script nevertheless occurs. The proof works for an arbitrary parameter carried from the preceding epoch.

The OpenTuring shortcut changes state 5 reading one to write one and move left to state 2. It reduces the startup from 431,118 steps to 386,820. [Startup](proof/Startup.lean) checks the shorter prefix. The proof of the unbounded run uses the new transition throughout.

[Reconstruction](reconstruct.py) applies the changes to the 143-state reference, removes label 93 and reuses it for the old state 142. The Lean proof reads the new file directly. The register graph keeps the previous address numbering to reuse the proofs of unchanged routines. Its 2,048 active instruction slots are supplemented by three unused copies of the test at address 1974, in slots 2, 1978 and 2050. All 2,051 slots are checked by [Closed](proof/Closed.lean). These slot numbers belong to the auxiliary register program.

## Proof endpoints

| Lean declaration | Statement |
| --- | --- |
| [`CountingMachine.table_checked`](proof/Numerical.lean) | The literal table halts from blank iff the calculus generates code 2. |
| [`Fiber.halt_iff_nfcs_refutation`](proof/Verified142.lean) | Halting iff NF+CS proves falsity. |
| [`Fiber.nonhalting_iff_consistent_nfcs`](proof/Verified142.lean) | Nonhalting iff NF+CS is consistent. |
| [`Fiber.verified142`](proof/FiniteMahlo142.lean) | Also carries over the finite Mahlo equivalence. |

The first-order theory `𝗡𝗙𝗔` in the support sources is `𝗡𝗙 ∪ 𝗖𝗦`. Its additional axiom asserts that every Cantorian set is strongly Cantorian. The two directions use the [model readback](proof/NFCSLower143.lean) and [injection construction](proof/InjectionTower146.lean). The logical reduction is inherited from the previous release. Some modules retain their historical names.

For each external natural number $n$, let $T_n$ be ZFC plus the existence of an $n$-Mahlo cardinal, with level zero meaning an inaccessible cardinal. The additional endpoint gives

$$
M_{142}\downarrow \iff \exists n\in\mathbb N\; (T_n\vdash\bot),
\qquad
M_{142}\uparrow \iff \forall n\in\mathbb N\;\operatorname{Con}(T_n).
$$

## Reproduction

Use Python 3.11 or newer and Lean 4.35.0. Run these commands from this directory.

```sh
sha256sum -c SHA256SUMS
python3 -B reconstruct.py
python3 -B reproduce.py --target Verified142 --jobs 2 --out build-nfcs
```

For the 137-module machine and calculus check, the Lean distribution and Python suffice. For the additional finite Mahlo theorem, use the second command below.

```sh
python3 -B reproduce.py --target Early142 --jobs 2 --out build-early
python3 -B reproduce.py --target FiniteMahlo142 --jobs 2 --out build-full
```

The NF+CS target checks 457 modules. The finite Mahlo target checks 492. Each run needs a fresh output directory. The two full builds need the pinned Mathlib dependencies and can take hours. Use `--prepared` if those dependencies are already on `LEAN_PATH`. Use `--unpack-only` to inspect the merged sources and their manifest without compiling.

The [build script](reproduce.py) checks the release manifest and the manifest inside the unchanged [support archive](NF_CS_Full_Lean.zip). It installs the eight [tower modules](tower/) and the [machine and logic sources](proof/). The replay rejects proofs using `sorry`, reports the endpoint axioms and runs Lean's kernel replay tool. No compiled Lean objects are needed from earlier machine releases.

The machine construction is by R. Gutin. The companion work on NF and NFU is by R. Gutin and E. Glazer. AI assistance was used for construction and verification.
