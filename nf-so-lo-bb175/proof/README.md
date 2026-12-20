# A 175-state binary machine for the witness calculus

R. Gutin · 20 December 2026

The 175-state table saves 67 states relative to the earlier 242-state NF + SO + LO construction. It is 15 states above the search target of 160. This is a candidate for the same consistency strength. Its exact formal endpoint is the point-and-map algebra defined in **source/Upper.lean**.

## What the theorem says

The machine starts in state 0 at the origin of a two-way infinite tape filled with zeros. Its working states are 0 through 174. State 175 is the halt state. The 350 lines of **source/machine.tm** give the current state, read bit, write bit, direction and next state. The sole halt transition is from state 44 reading zero.

The concluding theorem in **source/Conclusion.lean** is

```lean
theorem machine_iff_model : runsForever ↔ Nonempty Upper.Realization
```

Thus halting is equivalent to nonexistence of a realization of the algebra. The following stages have different levels of verification.

| Stage | Evidence |
|---|---|
| Literal table halts on the blank tape exactly when the number 2 is generated | Lean, Z160.machine_to_rules |
| Exact twelve-row program agrees with the 292 symbols in word.txt | Lean, Z160.word_matches |
| Failure to generate 2 is equivalent to existence of the algebra | Lean, PointModel.model_iff |
| Conditional, quantification, witness selection, predicate coding and the ultrafilter test | Lean, Simple through Ordering |
| Contradiction from a represented unbounded counter with maximal eligible values | Lean, PointModel.no_counter in Counters.lean |
| Unrolling and normalization in one direction, tree model in the other | Written argument in Argument.md |
| Comparison of the measured theory with pure NF + SO + LO | R. Gutin and E. Glazer, *Choice and Consistency Strength in NF and NFU*, version 15, Theorem 21.1 and §21.6. The manuscript identifies this as a written proof claim awaiting independent verification. |

Read **Rows.md** for the precise guards and numerical encodings. **NF_SO_LO_175.pdf** and its typesetting source give a continuous account of the argument. The names Z160, NFCS, Gate42 and numbered modules in the code come from earlier templates. The verified size and state numbers are in Verify.lean and Conclusion.lean.

The program searches a numerical closure system. The comparison with NF + SO + LO uses the two written steps in the table. No Lean proof of those steps, primitive recursive refutation translation for the new calculus or busy-beaver independence theorem under the target's own consistency hypothesis is asserted.

## Replaying the proof

The reference compiler is Lean 4.35.0 for x86-64 Linux. The proof needs Lean's bundled libraries and Python 3. No external Lean packages are needed. Use a clean extraction of the archive with lean and leanchecker on PATH. The machine and program files are byte-sensitive. Keep their LF line endings.

```sh
sha256sum -c SHA256SUMS
(cd decoder && python3 -B replay.py)
NJ=2 python3 -B build.py
python3 -B negative.py
REPLAY=0 python3 -B audit.py
```

The build compiles to a local build directory, uses one thread per Lean process and accepts NJ for the number of concurrent processes. It takes substantially longer than the Python replay. Set ZOUT to a different absolute directory for all proof commands if desired. For a fresh build, use a new empty build directory. To run the additional kernel recheck of every local module, omit REPLAY=0 when invoking audit.py. The dependency audit checks the named theorems against propext, Classical.choice and Quot.sound. The mutation tests change copies of a table entry and a program letter and require the corresponding Lean check to reject them.

The quick replay independently regenerates the twelve formulas and reconstructs the exact table from the saved parse. It checks the startup for 431,502 transitions, the 13 register tests, 768 ordinary data cases, 600 installation cases, a borrow case and 5,296 controller phases covering 3,613 instructions. This finite replay is supplementary. The unbounded run theorem is the Lean result.

## How the compression works

The prefix map uses a free map slot of an application with second name zero. The witness map shares a raw name with a stored point. The composition row applies only when the second name is positive. Evaluating at the witness absorbs the separate attainment rule. Choosing a witness to a two-valued test also gives unrestricted definable selection, which lets the projection tag use a single evaluation.

The table keeps 93 states from the NF130 template and uses 82 decoder states. There are 99 distinct internal subtrees. The decoder sometimes reads back into the preceding path and then advances again. This lets 18 states represent multiple subtrees. The reset path uses an existing fork. The comparison needs its own state. This gives 81 fork states and one comparison state.

The optional command below repeats the search that produced the saved layout. It needs a C++20 compiler compatible with g++, Python 3 and a Unix shell. The exact random trajectory can depend on the compiler and platform. The quick replay above is deterministic and independent of that search.

```sh
sh search/repeat.sh
```

The seed tree in search/zz1.init comes from the 177-state layout. The new program exchanges the parity used for sampling and storage. It reverses the storage equality and uses variable a for its map. That run used seed 95801 for 410 rounds and gave a 176-state starting point. The last search uses search/imp176.init, seed 76996 and a fixed program. The replay stops after 351 rounds. The selected layout uses 82 decoder states. The search admits provisional encodings which can fail on the machine. Only the exact selected table has the verification described here. The search is heuristic and gives no lower bound on the size of an equivalent machine.

## Provenance

The controller and Lean infrastructure build on the NF130 template and the finite-orders 169-state and second-order arithmetic verification work. The finite Python checks derive from the NF+AxCount register replay. The new material includes the measured witness calculus, its literal program, the tree layout and the point-algebra formalization. The archive records the search inputs and final verification logs. It contains no compiled Lean objects.
