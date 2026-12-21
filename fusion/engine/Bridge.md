# Why the table searches the eight rows

R. Gutin · Fusion for PA, Z₂ and ZF

The argument below adapts the program-independent parts of the ZF Fusion 157 proof. Its conclusion is that the checked binary table halts on blank tape exactly when the numerical calculus generates 2. The model argument in the accompanying paper identifies the strength of the eight rows. The Python checks here are finite computations. The accompanying Lean project proves the equivalence between blank-tape halting and generation of 2 for this table. The [sequent equivalence](../proof/POPWIP.lean) identifies that event with a POPWIP derivation of $\vdash 0\sim1$.

## Independent checks

From this directory, choose the candidate directory and run

```sh
case_dir=../machines/PA140
python3 -B crosscheck.py "$case_dir/machine.tm" "$case_dir/word.txt" ZF_Fusion_157.tm
python3 -B negative.py "$case_dir/machine.tm" "$case_dir/word.txt" ZF_Fusion_157.tm
```

The second command runs seven deliberate faults in memory. Neither script edits the inputs. The first accepts a different name for any of the three files and a startup step budget via `--budget`.

The reference table is identified by SHA-256 in the checker. The checker compares both transitions in each of states 2 through 32, 45 and 47. These include the selector chains, elementary rewrites and delimiter passes used in the unary proofs of the earlier archive (`Local`, `Short`, `Install` and their dependencies). The same elementary transitions therefore give the same engine laws. Only the program controller and startup require a fresh simulation. In particular, invoking the decrement of W for the first time needs separate treatment below.

The checker simulates blank startup with two arbitrary-precision binary rays. At the verified checkpoint the head is at position −10 in state 127. The seven values in order O, T, R, B, C, L, S are 0, 0, 9, 0, 31, 0, 49. The padding count is 444 and the control address is 342. The comparison includes all tape cells on both sides of the head.

The checker constructs a directed graph of arithmetic instructions using symbolic continuations. From the entry and each enabled engine return it follows literal transition rows on the complete 50-cell controller window. The path must produce the prescribed selector, or halt exactly at the designated stop. An extra test is allowed only when it decrements an empty register among the first seven, so its return is known and the data are unchanged. Every instruction occurrence must have a consistent outgoing window, including on joins. Different occurrences may reuse the same window.

A support records which registers are nonzero. Increment adds a register to the support. Decrement on a nonzero register considers both possible resulting supports, and decrement on zero takes its failure branch. This overapproximates every concrete run. The search visits instruction/support pairs to closure and confirms every success return and every decrement failure return. Each route is checked before discarding a repeated pair. The engine returns in finite positive time by the unary laws, and the controller paths are finite by direct simulation. Induction over routes gives the forward simulation, and any infinite arithmetic computation accounts for unboundedly many physical steps without a physical halt.

## From arithmetic instructions to a stack

Write $P(x,y)=(x+y)(x+y+1)/2+y$, $I(x,y)=2P(y,x)$ and $E(x,y)=I(x,y)+1$. A stack beginning with $x$ and with remainder code $y$ has code $P(x,y)$. The empty code is zero. A positive terminal entry will distinguish the bottom from an empty remainder while an epoch runs.

At the start of `pack` let $T=x,L=y,O=0$. The first pass puts $y$ in O and $x+y+1$ in T. Moving T to L, decrementing L once, then entering the count loop adds $x+y$ to O. Subsequent passes add $x+y-1$ down to zero. The total is $P(x,y)$. The final transfer deposits that value once or twice as requested. Conversely, after consuming $n$ units in `unpack`, the pair $(L,O)$ is the inverse pair of $n$. A step sends $(a+1,b)$ to $(a,b+1)$, or $(0,b)$ to $(b+1,0)$. Both raise the code by one. The final transfer returns O to the source register. This proves the push, field extraction and star blocks by substitution. In particular the star block produces $I(x,y)$ from a popped $x$ and current top $y$.

For the comparison block, the first pass decrements C and T in that order. If C runs out before T fails, B is drained into T twice, T drains fully and the result is zero. If T fails with just the final decrement of C successful, B becomes the result. If C has a positive surplus, the transfer drains B into T and the last C test consumes another unit before re-entry. On re-entry both R and B are zero. The retry forms a fresh comparison operand and reduces the remaining C surplus strictly whenever it retries. All retries terminate with zero. Thus comparison with input $C=h,T=z,B=u$ gives $u$ exactly in the case $h=z+1$, and zero otherwise, clearing B and C. The preceding B-push and star set $z=I(t,u)$, where $t$ was the old top.

## Commands

Use $(t,s,h,p)$ for the current top, the rest of the stack in top-first order, the cache and the accumulated parameter. Feeding a list into the cache takes its head into $h$, leaves its tail in $s$, and clears $p$. The new top is specified separately. Let $W=P(j,P(d,w))$ be the next cursor, with remainder $w$. There are three commands.

* $M_d$ for $j=0$ signals a hit if the old cache is 2. It feeds $s$ with top $t$ and sets the parameter to $p+d$.
* $D_d$ for $j=1$ feeds $s$ with top $p+d$ if $h=E(t,p+d)$, and zero otherwise.
* $A_{d,k}$ for $j=k+2$ feeds the generated rows, followed by $E(0,h)$, the old top and $s$, with new top zero. The blocks run with $a=k,k-1,\ldots,0$, fixed $b=p+d$ and $c=h+1,h+2,\ldots,h+k+1$.

In the last command the partial header forms $E(0,h)$ after saving $t$. Each postfix row pushes one result, as checked by its parse. Rows are therefore fed in reverse order of production. The final row of the $a=0$ block is compared, then discarded. Its expression includes C, and both operations dominate every input. Its value $v$ therefore satisfies $c\le v<E(v,b)$, so the comparison always produces zero. Exactly seven rows survive from that block and eight from each earlier block. The command increases the length of $s$ by $8k+8$. Each other command removes one entry whenever one is available.

## Startup and installation of W

At the seven-register checkpoint the entry runs the partial header, then ten blocks with $(a,b,c)=(9,0,32),\ldots,(0,0,41)$. No operation in this part requires W. The last result is discarded, the penultimate result becomes the cache and the other 79 entries, including the header, sit on the old tail $[5,1,1]$ of code 49. This gives a positive S. Restoring S enters the first W-decrement.

On a seven-slot file this selector creates an eighth slot of value zero by spending one unit from S. It has the same successor as an ordinary successful W-decrement starting from the reduced stack and $W=1$. The pre-existing positive padding permits the installation pass. The identity

$$P(x,y)-1=P(x+1,y-1)\quad(y>0)$$

propagates through the 79 entries and leaves a tail of code 48, which is $[6,2]$. The checker evaluates the entries directly to verify that none of the 79 incremented values or the following 6 equals 2. The first command at cursor 1 is $D_0$, so the old cache is ignored for hit detection. Its parameter is zero. Cursor 0 then issues $M_0$ repeatedly. The terminal 2 is popped into an empty remainder, triggering a reset before it can be tested. This starts the ordinary enumeration at epoch 2.

## Why every proof can be detected

A safe code is a generated number, or $E(0,x)$ for a safe $x$, iterated finitely. A sequent with no premises has even code $I(x,y)$. A sequent with a first premise of code $u$ and remaining sequent of code $v$ has odd code $E(u,v)$. Each permitted row has this form, and POPWIP removes one premise. Any safe even code is generated, so matching the first premise of a generated sequent against a safe top uses an actual proof of that premise. Removing an added header gives a safe code directly. Thus the commands preserve safety of the top, stack and cache from a fresh epoch. A hit implies generation of 2.

For the converse, record each hit and continue the abstract commands. The actual machine stops at the first hit. Call a sequence a builder for $x$ if it leaves top $x$, pushes the old top onto the old stack and clears cache and parameter, from every input. Put $S=A_{0,0}M_0^7$. This sequence pushes the old top with new top zero, cache $E(0,h)$ and parameter zero. Hence $S S D_0$ builds zero, and $S D_h$ promotes cache $h$ to the top with the old top in cache and the old stack unchanged.

* To build an available row $x$ at $(a,b,c)$, build zero and issue $A_{b,a+c-1}$. The desired block occurs after $c-1$ earlier blocks. If the generated list in feed order is $l,[x],r$, issue $|l|$ copies of $M_0$, promote $x$, then issue $|r|+2$ copies of $M_0$. This leaves cache zero and exactly the saved old top above the old stack.
* To apply POPWIP to $\vdash P$ and $P,\Gamma\vdash R$, build zero, build the pending sequent of code $E(x,y)$, build the proved premise of code $x$, then use $M_0 D_y$. This builds $\Gamma\vdash R$ with code $y$.

Induction supplies a builder for every generated number. A builder for 2 followed by $S M_0 M_0$ forces a hit from any initial data, provided the command sequence is delivered before bottom-of-stack reset.

## Why the cursor delivers the sequence

Epoch $n$ has a hidden final entry $n+1$ below an initially empty ordinary stack. When a pop would read past the ordinary stack, that final entry is popped and the reset writes a fresh stack with terminal entry $n+2$. It clears top and cache, keeps the accumulated parameter and adds $n+1$ to the remaining cursor. Let $r(x)$ be the cursor residue after playing an epoch from cursor $x$. The stopping point depends only on stack lengths. Write $t(x)$ for the second inverse-pair coordinate. Then $2t(x)\le x$, so a positive cursor strictly decreases on fetching, and cursor zero drains the stack. Thus every epoch is finite and $r(x)\le t(t(x))$. Moreover $r(x)=0$ if the first field $j\ge t(t(x))+2$, since the initial axiom command builds a stack at least as long as the remaining cursor.

The actual epoch cursors satisfy $x_2=2$ and $x_{n+1}=n+1+r(x_n)$, so $n\le x_n\le 2n$ by induction. For any $k\ge3$, set $a=k+3$, $b=P(0,k)$, $N=P(a+b,0)$ and $Q=P(a,b)=N+b$. Throughout $[N,Q]$ the first field is at least $a$ and the second at most $b$, so the remaining cursor is at most $k$. The residue vanishes on this interval. Also $x_N\le Q$. Indeed $x_{N-1}\le2N$, and $t(t(z))>b$ would force $t(z)\ge P(0,b+1)\ge 2(a+b)$ and hence $z>2N$. The middle inequality follows from $4\le a<b$ and the pairing formula. This places $x_N$ within the interval and forces $x_Q=Q$.

Encode a desired command sequence by nesting the two fields of each command around terminal cursor 3. The resulting code $k$ is at least its length plus 3. At epoch $Q$ the first command is $A_{0,k+1}$ with remaining cursor $k$. It supplies enough stack for the entire desired sequence. Hence a finite derivation of 2 forces a hit, completing the converse.

The corresponding earlier proof modules are `Actions133`, `Compile133`, `March133`, `Projection`, `Quartic`, `Bands133`, `Carry133`, `Store133` and `Late133`. The argument uses the same construction with eight rows, the Horn and final-row conditions, and the fresh startup checks above.
