# Local reductions tested on the 160-state table

Run `sh search/check.sh` from the package root with Python 3, GNU C++20 and a POSIX shell. The script compiles both programs in a temporary directory, runs the searches and checks the five saved summaries. Times depend on the processor. The finite search is separate from both Lean proofs.

## Scope

The fixed checkpoint is state 127 at cell 39 of the 50-cell control window, with address 598. The graph comes from the ten program rows. During search, the 50-bit control words assigned to the 2,372 instructions can change, provided that the same instruction consistently gets the same word. Every enabled return must work. The checker allows extra decrements on registers that are known to be empty. It limits each phase to 2,000 transitions. No candidate reached the point of needing an independent blank-tape startup test.

In [physical160.cpp](physical160.cpp), the controller labels are 1 and 27 through 159 except 32, 47 and 127. The special halt edge at state 44 is preserved. The register routines are fixed. Search replaces selected actions with all choices of write bit, move and surviving nonterminal label, keeping a partial assignment only while reachable obligations allow it. The budgets in [check.sh](check.sh) bound the number of action trials per search case. A budget expiration would be reported as unresolved.

| Experiment | Cases excluded | Cases left open |
|---|---:|---:|
| [Merge two controller labels and synthesize both actions](pairs.log) | 8,515 | 0 |
| [Absorb a controller label into 0 or 127](startpairs.log) | 260 | 0 |
| [Redirect a controller label to a fixed register routine](engine.log) | 3,510 | 0 |
| [Delete a controller label with one external incoming transition and allow one additional edit](incoming.log) | 17,817 | 0 |
| [Route 40 on 0 to 120, remove 159 and resynthesize 120 on 1 plus one other action](comparison.log) | 262 | 0 |

The rows describe different neighborhoods and may overlap. The table counts cases, not distinct machines. In the fixed-register redirection experiment there are no synthesized actions, hence the zero trial count in its log. These experiments leave open different programs, other address conventions, larger simultaneous edits, different register routines and different checkpoints.

## A conflicting pair of names

Run `python3 -B search/rejected.py` to reconstruct the [rejected layout](rejected.layout) in memory. The [script](rejected.py) checks all ten schemata against the formulas, independently of row order in the [options](rejected.options). It confirms [431,118 startup steps and 3,600 control phases](rejected.log). These finite tests only concern execution of the trial program. They give no reason to accept it as a consistency machine.

The trial used $Q(a)=[0,E(a,0)]$ and $L=[0,E(1,0)]$. This makes $Q(1)=L=41$, checked directly by `shared_tag`. But row J at $a=1$ requires $Q(1)(t)=H(H([t,w]))$ for some $w$ depending on $t$. Taking $t=[x,y]$ gives $x=L([x,y])=H(H([[x,y],w]))$. Thus every point would have to be in the image of $H$.

[Collision.lean](Collision.lean) proves that this is impossible in the main interpretation. If every point were pure, we could store the test that negates the result of reading a point at its own encoded address, and then apply the test to its own code. This gives a contradiction. The [proof check](collision.log) rules out this particular identification in that interpretation. It leaves other 159-state constructions open.

After building the main project with its default build directory, run the following command from the package root.

```sh
(cd search && export LEAN_PATH="$PWD/../build" && lean -j1 -DElab.async=false -o "$LEAN_PATH/Collision.olean" Collision.lean && leanchecker --verbose Collision)
```
