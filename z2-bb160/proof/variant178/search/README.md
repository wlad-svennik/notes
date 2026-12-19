# Local reductions tested on the 178-symbol variant

Run `sh search/check.sh` from the variant178 directory with Python 3, GNU C++20 and a POSIX shell. The script compiles both programs in a temporary directory, runs the searches and checks the five saved summaries. Times depend on the processor. The finite search is separate from both Lean proofs.

## Scope

The fixed checkpoint is state 127 at cell 39 of the 50-cell control window, with address 598. The graph comes from the ten program rows. During search, the 50-bit control words assigned to the 2,371 instructions can change, provided that the same instruction consistently gets the same word. Every enabled return must work. The checker allows extra decrements on registers that are known to be empty. It limits each phase to 2,000 transitions. No candidate reached the point of needing an independent blank-tape startup test.

In [physical160.cpp](physical160.cpp), the controller labels are 1 and 27 through 159 except 32, 47 and 127. The special halt edge at state 44 is preserved. The register routines are fixed. Search replaces selected actions with all choices of write bit, move and surviving nonterminal label, keeping a partial assignment only while reachable obligations allow it. The budgets in [check.sh](check.sh) bound the number of action trials per search case. A budget expiration would be reported as unresolved.

| Experiment | Cases excluded | Cases left open |
|---|---:|---:|
| [Merge two controller labels and synthesize both actions](pairs.log) | 8,515 | 0 |
| [Absorb a controller label into 0 or 127](startpairs.log) | 260 | 0 |
| [Redirect a controller label to a fixed register routine](engine.log) | 3,510 | 0 |
| [Delete a controller label with one external incoming transition and allow one additional edit](incoming.log) | 18,079 | 0 |
| [Route 40 on 0 to 120, remove 159 and resynthesize 120 on 1 plus one other action](comparison.log) | 262 | 0 |

The rows describe different neighborhoods and may overlap. The table counts cases, not distinct machines. In the fixed-register redirection experiment there are no synthesized actions, hence the zero trial count in its log. These experiments leave open different programs, other address conventions, larger simultaneous edits, different register routines and different checkpoints.
