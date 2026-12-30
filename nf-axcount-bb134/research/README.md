# One field per command

R. Gutin · 30 December 2026

The verified 134-state machine unpairs its cursor twice to read a command and a numeric argument. One possible saving is to remove the second unpair. This file checks the logical part of that proposal, for the seven rows of this bundle.

| Field | Operation |
| --- | --- |
| 0 | MAN, increasing the pending argument by one |
| 1 | MODE, using the pending argument as it stands |
| k + 2 | AX at rank k, using the pending argument as it stands |

[SingleField.detects](SingleField.lean) says that code 2 is generated if and only if there is a finite list of fields that causes detection from every initial abstract machine state. Detection means encountering MAN with cache 2. The reverse implication uses only the empty safe state. The operational semantics and safety proof come from the original machine.

## How to get an arbitrary argument

MODE with pending argument zero always sets the top to zero. It consumes one cache entry, even on a failed comparison. AX at rank zero, followed by six such commands, exposes the header E(0,h) and saves the old top. Calling this sequence twice and then executing MODE gives a push of zero that clears both the cache and the argument.

When the top and cache are zero, push n zeroes and execute n MANs. The stack, top and cache return to their original values and the pending argument is now n. The proof uses this construction when loading an instance of a row. When promoting a positive cached value n+1, it instead stops one step before the header, inserts n spacers and uses n+1 MANs to expose the header. MODE now reads E(0,n+1) and sets the top to n+1.

For detachment of y from x and E(x,y), the zero case needs only a push. When y is positive, save the implication, insert y−1 spacers, then build x. Exactly y MANs put the implication in the cache, leave x on top and set the argument to y. MODE concludes the step.

## Scope and reproduction

This proves finite-script expressiveness. A smaller binary machine would still need a physical controller, a working blank-tape startup and a coverage proof for the new cursor recurrence. The script construction prioritises existence and can be very long.

After a successful Numerical or EndToEnd build, run the following from the main directory, substituting the output directory name if needed.

```sh
sh research/check.sh build-machine
```

The check compiles the alternative proof and runs `leanchecker SingleField`. It is separate from the main endpoint.
