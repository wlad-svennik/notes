# Replaying the 134-state NF + AxCount result

R. Gutin · 30 December 2026

This supplements the [full proof](../). The search and the OpenTuring startup check run independently of the full build. The last step of the OpenTuring proof imports the full proof of the mathematical equivalence.

## Reconstruct the machine

From this directory use Python 3.11 or newer. The first command checks the files. The next three commands reconstruct the transition table, compare it with the packed machine’s input and rebuild the decoder from the winning parse tree. The last command requires GNU g++ with C++20 support.

```sh
sha256sum -c SHA256SUMS
python3 replay134/replay.py --output rebuilt
cmp rebuilt/machine.tm openturing134/Ax134.tm
python3 replay134/replay.py --route --reference rebuilt
```

To repeat the search from the 135-state layout, run `python3 replay134/replay.py --search`. With GCC 14.2, seed 572932 and 26.2 million evaluations, the replay reproduced all 94 emitted layouts byte for byte. Line 90 was the first 42-state decoder. Different floating-point optimisations can change the stochastic trajectory. See [search notes](replay134/SearchNotes.md) for the row substitution, decoding and checks.

## OpenTuring

With Lean 4.35.0 installed, run the following command from this directory.

```sh
bash openturing134/check.sh
```

* [Exact134.lean](openturing134/Exact134.lean) proves that the eight-bit packed machine renders to every byte of [Ax134.tm](openturing134/Ax134.tm). It verifies the canonical packed table and sole halt transition.
* [Replay134.lean](openturing134/Replay134.lean) proves the exact live configuration at step 385,830 from the blank tape. The OpenTuring tactic proposes a sequence of short segments and Lean checks them by kernel reduction. Neither theorem uses any axioms. This finite prefix alone cannot decide eventual halting.

For the unbounded theorem, first run the [full build](../#reproduction) from the parent directory. Then return here and supply the resulting directory to the same script.

```sh
bash openturing134/check.sh ../build-full/NF_CS_Full_Lean
```

For a prepared build, set `AX_MATH_PATH` to its absolute colon-separated Lean dependency paths. Otherwise the script obtains them from the project’s Lake environment.

[Adapter.lean](openturing134/Adapter.lean) proves agreement for arbitrary run lengths. [Verified134.lean](openturing134/Verified134.lean) proves agreement on all 268 transitions and imports the main proof to obtain `Ax134.verified`. In the packed semantics, blank-tape halting is equivalent to NF + AxCount proving a contradiction. Nonhalting is equivalent to consistency. These statements establish an upper bound and leave the outcome open.

See the [verification log](checks.log) for the results of both checks.

The four [OpenTuring](https://github.com/jamesyc/OpenTuring/tree/a7c69d95ed063587a2d5d934a70c5a40b7faa0a6) modules are distributed with [James Chang’s MIT license](openturing134/OpenTuring/LICENSE). The adapter uses R. Gutin’s earlier TenMachines construction. See [sources and credits](replay134/SOURCES.md) for the search. AI assistance was used in construction and verification.

## Why the apparent NF + CS improvement failed

The [rejected word](obstruction/Rejected.txt) fits a 141-state controller, but its oriented equality rules lose the ability to derive the target. Write a possible derived equation as a pair $(x,y)$. Start with $(0,0)$. Every rule preserves the relation

\[
  (x>0\ \land\ y>0)\quad\lor\quad(x=0\ \land\ y\text{ even}).
\]

For example, the exchange rule needs $(c,a)$ and $(c,b)$ with positive $c$. Both $a$ and $b$ must then be positive. The reversed diagonal rule can produce a left side of zero, but its right side is always an even application code. Thus $(0,1)$ is impossible. This rules out that derivation system. It gives no lower bound on the state count.

[Obstruction.lean](obstruction/Obstruction.lean) proves the invariant for all natural substitutions in the seven fully detached Horn rules, even granting every instance of the last row. The generator prints the constructors from the postfix file. The proof concerns the rule system only. It makes no assertion about the behaviour of the rejected machine outside that system.

```sh
python3 replay134/projection.py obstruction/Rejected.txt replay134/winning.layout
cd obstruction
python3 generate.py | cmp - Obstruction.lean
LEAN_PATH=. lean -o Obstruction.olean Obstruction.lean
LEAN_PATH=. leanchecker Obstruction
```
