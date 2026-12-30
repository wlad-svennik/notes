# Why omitting the reset loop preserves completeness

The register program can keep the old top when it starts the next search. The apparent difficulty is that its cursor can then jump over a desired script. The solution is to encode a script at a carefully chosen target and bound jumps in terms of the *distance left*.

## From the table to an epoch

The [binary file](machine.tm) starts on a blank tape at state 0. [Startup](proof/Startup.lean) and [Origin](proof/Origin.lean) certify a prefix of 386,820 transitions ending in the seven-register frame. In state 5, reading one, the new table goes left to state 2. [Local](proof/Local.lean) and [Blocks](proof/Blocks.lean) prove the resulting shorter unary shifts directly. The graph proof in [Closed](proof/Closed.lean) checks the controller returns against the new binary instructions.

Two changes are important in the register program.

* **Comparison.** An initial increment of T immediately cancels against its test. If C runs out first, the failed test leads to a decrement of B. A success returns to the same C test, and a failure returns to the T test. This drains B and the excess of T. If C has a surplus, the final C test can still return to rank dispatch. [Reentry](proof/Reentry.lean) proves termination by descent on C after B has been consumed. [Compare](proof/Compare.lean) checks the actual entry and retry paths. The output is the original B when the original C equals T plus one, and zero otherwise.
* **Reset.** An empty S goes directly to the increment of T. Each successful test of C adds one to W and then one to T. At the failed test the pair stored in S is $P(C+1+t,0)$, where $C$ and $t$ are the original cache and top. The proof is [reset133](proof/Reset.lean).

Here $P(a,b)=(a+b)(a+b+1)/2+b$. Write $h,v$ for its two inverse projections. Each command consumes two fields, a tag and an argument. The cursor $P(f,P(a,x))$ therefore leaves $x$. Tag zero is MAN, tag one MODE and tag $k+2$ AX of rank $k$. The exact stack operations are in [Actions133](proof/Actions133.lean).

An epoch starts with a stack whose last element is the sentinel $n+1$, input cursor $x$, arbitrary parameter $p$, and zero top and cache. Ignore hit flags temporarily, recording them for the final equivalence. At the last feed the sentinel enters the cache. Write $r,t$ for the residual cursor and final top. [Store133](proof/Store133.lean) proves that the next epoch has

$$
n'=n+1+t,\qquad x'=n+1+r.
$$

The parameter passes through from the last command. [Ready133](proof/Ready133.lean) establishes the first epoch at $n=x=2$, with $p=0$.

## How much can be skipped?

Both $r$ and $t$ are bounded by $v(v(x))$. For the top, an initial MAN or MODE ends immediately with zero top. An initial AX clears both top and parameter. After that, each command increases their sum by at most its argument. At cursor $y$ the remaining argument sum is at most

$$
B(y)=h(v(y))+v(v(y))\le v(y).
$$

See [Budget142](proof/Budget142.lean). In particular $x\le 2n$ is preserved since $2v(x)\le x$.

Given a finite script $u$, end its encoding with AX of argument zero and rank 63, followed by terminal cursor 128. Insert sufficiently many rank-zero AX commands with argument zero between $u$ and this last AX. This makes the encoded cursor $k$ arbitrarily large and ensures each field $f$ has a suffix $y\ge f$. Prefix a loading command, obtaining the target

$$
N=P(k+3,b),\qquad b=P(0,k).
$$

At $N$ the first command supplies enough stack entries to play all of $u$. Throughout the interval $[N-b,N]$ the residue is zero. Indeed $N-d=P(k+3+d,b-d)$ there, and $v(b-d)\le k$, so even the shifted loading command supplies enough entries before the positive cursor runs out.

The two local estimates are the key to the proof.

* For $1\le d\le128$, the shift identity $P(f,y)-d=P(f+d,y-d)$ propagates all the way to the last AX. There is space to execute it even if shifting changes earlier commands. Its fresh cache and the next cache are at least 32, and its remaining cursor is below 128. The first two remaining arguments have sum at most 5, and the cursor after them is zero. A MODE producing a positive top would have to match $E(0,a)=a(a+1)+1\le31$. If the first command is itself AX, its new cache is again at least 32. Thus $t=0$. See [TinyCache142](proof/TinyCache142.lean) and [Padding142](proof/Padding142.lean).
* For $128<d\le b$, each completely shifted tag is AX. At the first field with suffix $y<d$, we have $f\le y$ and $v(P(f,y)-d)\le f+y<2d$. If it is a tag, the preceding AX cleared top and parameter. If it is an argument, its already shifted tag is AX, which clears both. In either case the remaining cursor $z$ satisfies $v(z)<2d$. Since $B(z)^2\le 2v(z)+1$, we obtain $4(1+t)\le d$. [Shift142](proof/Shift142.lean) handles both positions of the first such field. The loading tag always absorbs the shift, so the incoming parameter is harmless even if the loading argument is the first field to fail.

## Why the cursor reaches the exact target

Put $D=3k$. While $n\le N$, the bound $x\le 2N$ implies $v(v(x))\le D$, and $b\ge4D+4$. [Epoch142](proof/Epoch142.lean) establishes these inequalities using the pairing formula. Choose $k$ large enough that the initial sentinel index lies below $N-b+D$.

At the first epoch $j$ with $n_j\ge N-b+D$, the preceding bounds give $N-b+D\le n_j\le N-b+2D+1$ and $|x_j-n_j|\le D$. Thus $x_j$ lies in the interval, and $x_{j+1}=n_j+1$ does too. The positive distances $d_i=N-x_i$ satisfy $d_j\le 2d_{j+1}$.

For successive points in the interval the recurrence becomes

$$
d_{i+2}=d_{i+1}-1-t_i.
$$

If $d_i\le2d_{i+1}$ and $d_{i+1}\ge2$, the local estimates give $1+t_i\le d_{i+1}/2$. The next distance decreases strictly and stays at least half the previous distance. At distance one, the preceding distance is at most two, so $t_i=0$ and the next cursor equals $N$. This descent is formalized in [Crossing142](proof/Crossing142.lean).

[Late133](proof/Late133.lean) now obtains every script after a single loading command. Apply this to the script in [Compile133.detects](proof/Compile133.lean), which works from every abstract state. Conversely any recorded hit implies generation of code 2. [Join133](proof/Join133.lean) puts the finite epochs together and [Numerical](proof/Numerical.lean) transfers the equivalence to the literal binary machine.
