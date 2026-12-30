# Why a shorter proof search still finds every proof

The [PA table](machines/PA139/) illustrates the transfer. Its eight rows occupy 133 postfix letters, exactly as in PA140. Its register program has 1,925 reachable instructions in place of 1,928. The same two changes remove three register instructions for each of the other seven programs. The binary decoder shares instructions, so the saving at the tape level is one state.

## 1. Reuse a failed comparison

Let $c,t,b$ be the values of C, T and B at the comparison. The desired result in T is $b$ if $c=t+1$ and zero otherwise. For example, with $t=3$ and $b=7$ the inputs $c=3,4,5$ give $0,7,0$ respectively.

The [new routine](full/templates/Reentry.lean) increments T and immediately tests and decrements it. It then tests C and T alternately. An unsuccessful C test leaves C zero. We can therefore decrement B and go straight back to the same C test. This repeatedly consumes B. When B runs out, the T test consumes any remaining T through the same loop. On the other branch, if C outlasts T, B survives the first pass. Any positive surplus after that pass forces another comparison with B already zero. The retry decreases C, even though the newly computed T can grow. The [concrete comparison theorem](full/templates/Compare.lean) proves the result for every input.

## 2. Keep the old top at reset

The old program cleared T when S was empty. The [new reset](full/templates/Reset.lean) proceeds directly to the refill. Write $n+1$ for the sentinel at the bottom of the stack. Let $t$ be the last top and $r$ the unconsumed cursor. The refill adds $n+1$ to the cursor. The next sentinel incorporates the old top, giving

$$
 n' = n+1+t, \qquad w'=n+1+r.
$$

Thus a single step can skip several index values. The cursor itself need not be monotone. To establish completeness, it suffices to hit a carefully chosen encoding of each finite script.

## 3. Force a chosen script to occur

Write $P(x,y)=(x+y)(x+y+1)/2+y$. The identity

$$
 P(x,y)-d=P(x+d,y-d)\qquad(0\le d\le y)
$$

explains why a slightly smaller cursor can be useful. For $P(2,5)=33$, moving back three places gives $30=P(5,2)$. The first field increases and the remaining code decreases by the same amount.

The [padding proof](full/templates/Padding142.lean) puts a prescribed finite script into a long code $k$ with a controlled suffix. Prepending a load instruction gives a target

$$
 b=P(0,k),\qquad N=P(k+3,b).
$$

At $N$ the first instruction loads enough entries to run the entire prescribed script. The [bounds on a run](full/templates/Epoch142.lean) apply with $D=3k$.

* Up to index $N$ the two errors $r,t$ are at most $D$. The index grows by at least one. Thus once the index passes the lower threshold, the cursor enters the interval $[N-b,N]$ with room to spare.
* Inside that interval, the initial load guarantees $r=0$. If $d=N-w$ lies between 1 and 128, the [cache estimate](full/templates/TinyCache142.lean) gives $t=0$.
* For $128<d\le b$ the [field estimate](full/templates/Shift142.lean) gives $4(1+t)\le d$. This controls the jump two cursor positions later.

Indeed, with both residues zero the recurrence reduces to
$$
 w_{i+2}=w_{i+1}+1+t_i.
$$
Put $d_i=N-w_i$. The initial pair satisfies $d_i\le 2d_{i+1}$. If $d_i>128$, the jump is at most $d_i/4\le d_{i+1}/2$. Thus $d_{i+1}\le 2d_{i+2}$ persists. If $d_i\le128$ the jump is exactly one, so either the target is reached or the same inequality persists. Each positive distance strictly decreases from the second term onward.

The [crossing lemma](full/templates/Crossing142.lean) combines these estimates and proves that the cursor takes the exact value $N$. The result [Ranked133.coverage](full/templates/Late133.lean) puts the desired script immediately after a single loading instruction. A derivation of 2 has a script that works from any incoming abstract state. In the reverse direction, every hit corresponds to a derivation. This handles arbitrary run lengths.

## 4. What has to be checked again for each word

* The [row generator](full/coverage_templates.py) specializes the formula proofs. Retained clauses have the required Horn form. Occurrences of C in the last three rows give the bounds for the last-row omission and for the two exposed cache entries. The [startup proof](full/templates/Ready133.lean) checks the initial borrowed stack and excludes an accidental hit while clearing its $10m$ entries for $m$ rows.
* The [table transformation](full/transfer.py) redirects the shared transitions, including the decoder sites that originally wrote 0 and moved left to 52. State 93 has no incoming edge afterwards. The last working state takes its number, the halt label decreases by one, and the faster transition on state 5 reading 1 is installed.
* From blank the positive cases reach state 127 at head position $-10$, with padding 444 and register values $(0,0,9,0,31,0,49)$ before the eighth register is installed. The address is 342 except for SOLO172, which uses 1622. Each published startup time is 44,900 steps less than that of its unmodified reference. The acceleration on its own saves 44,908 steps on these inputs. The chosen shared controller adds eight startup steps.
* For each enabled register outcome, the [controller proof](full/templates/Graph.lean) checks the next operation and its address. Additional failed subtractions are permitted only when the support invariant guarantees zero. The generated proof array retains three redundant entries to preserve the offsets used in the footer lemmas. The generator's `COUNT` includes these entries. The [independent checks](logs/crosscheck.log) count reachable instructions only.
* Each model argument imports the newly checked machine theorem. File spelling is checked against the literal inputs, including the final newline. The interpretation depends on the program. See [the table and scope of the results](README.md).

A controller check starts from a specified configuration. Only a separate proof from the blank tape licenses using it. For [Z147](rejected/Z147/) the new table passes all controller tests from the specified entry but the actual blank run enters a permanent rightward scan. This is why the transfer requires both checks.
