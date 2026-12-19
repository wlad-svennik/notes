# Local reductions tested on the 159-state table

Run `sh search/check.sh` from the package root with Python 3, GNU C++20 and a POSIX shell. The script compiles both programs in a temporary directory, runs the searches and checks the five saved summaries and the startup counterexample. Times depend on the processor. The finite search is separate from both Lean proofs.

## Scope

The fixed checkpoint is state 127 at cell 39 of the 50-cell control window, with address 598. The graph comes from the ten program rows. During search, the 50-bit control words assigned to the 2,371 instructions can change, provided that the same instruction consistently gets the same word. Every enabled return must work. The checker allows extra decrements on registers that are known to be empty. It limits each phase to 2,000 transitions. One candidate required a separate startup check.

In [physical159.cpp](physical159.cpp), the controller labels are 1 and 27 through 158 except 32, 47 and 127. The special halt edge at state 44 is preserved. The register routines are fixed. Search replaces selected actions with all choices of write bit, move and surviving nonterminal label, keeping a partial assignment only while reachable obligations allow it. The budgets in [check.sh](check.sh) bound the number of action trials per search case. A budget expiration would be reported as unresolved.

| Experiment | Cases excluded | Budget exhausted |
|---|---:|---:|
| [Merge two controller labels and synthesize both actions](pairs.log) | 8,385 | 0 |
| [Absorb a controller label into 0 or 127](startpairs.log) | 258 | 0 |
| [Redirect a controller label to a fixed register routine](engine.log) | 3,483 | 0 |
| [Delete a controller label with one external incoming transition and allow one additional edit](incoming.log) | 17,681 | 0 |
| [Route 40 on 0 to 120, remove 158 and resynthesize 120 on 1 plus one other action](comparison.log) | 259 | 0 |

The rows describe different neighborhoods and may overlap. The table counts cases, not distinct machines. In the fixed-register redirection experiment there are no synthesized actions, hence the zero trial count in its log. These experiments leave open different programs, other address conventions, larger simultaneous edits, different register routines and different checkpoints.

## Why the comparison trial fails

The last experiment also found one controller candidate. Remove 158, renumber halt to 158, and replace the three actions with `40 0 0 L 120`, `120 1 1 L 133` and `127 0 1 L 69`. The [test](rejected.py) reproduces all 3,480 controller phases and register checks from the initialized checkpoint. See the [log](rejected.log).

After 49 steps from blank tape the machine reaches state 127 at position −13 with every cell at or to the left of the head blank. Starting in this condition, the next 22 transitions never consult a cell to the right of the starting position. The head returns to state 127 ten cells farther left with the same blank half-line. Translation and induction repeat this block forever. The machine cannot reach the intended startup checkpoint. The program on the initialized tape therefore gives no verification of this trial from blank tape.

### Lean verification of the failure

[Drift.lean](Drift.lean) imports the published machine, drops its last state and makes the four transition changes including halt renumbering. It proves the 49-step prefix and the 22-step recurrence for an arbitrary right tail. The theorem `Trial158.bounded` bounds the left tape integer by $2^{49}$ at **every** time. This excludes the exact initialized tape in [Startup.lean](../source/Startup.lean), as proved by `Trial158.misses_checkpoint`. It also proves `Trial158.never_halts` without a model of arithmetic. See the [axiom audit and kernel replay](drift.log).

After running the main build with its default output directory, run the following commands from the project root.

```sh
(cd search && export LEAN_PATH="$PWD/../build" && \
 lean -j1 -DElab.async=false -o "$LEAN_PATH/Drift.olean" Drift.lean && \
 leanchecker --verbose Drift)
```

### Attempts to repair startup

Restore `127 0 1 L 120` so that the machine follows its old route during startup. This breaks a controller path that previously reached state 127 on a zero. The [repair searches](repairs.cpp) keep this restored transition, the halt transition and the 158 working labels fixed.

* In the [relay search](relay.log), state 120 on a 1 writes 1 and moves right to a controller label $u$. One action at $u$ and one other controller action may change. The search includes $u=127$ with only its 1 action eligible. It tests 65,536 ordered choices of the two editable actions.
* In the [direct search](direct.log), state 120 on a 1 keeps the trial's action. The search tests 8,123 pairs of edits with at least one on a selected list of actions around the divergent traces. Each integer in that list is twice the state number plus the scanned bit.

The search counts editable locations even when the solver chooses an unchanged action. It found no solution in either family. Each log gives the case count, successes, unresolved cases and individual action trials. Run `sh search/repairs.sh` from the project root to reproduce the results. These are finite C++ searches with the same checkpoint and phase limits as above. They do not exclude other 158-state designs.
