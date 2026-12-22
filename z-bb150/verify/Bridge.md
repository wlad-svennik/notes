# Why the binary table enumerates the specified proofs

R. Gutin

Let $m=8$ be the number of rows in `word.txt`. The argument keeps $m$ explicit to show how the sweep, row index and startup depend on the program length. The [verifier](verify.py) checks finite facts about the literal transition table and the numerical program. The argument below supplies the inductions for unbounded computations. The interpretation of the calculus in set theory is a separate argument.

## Claim and hypotheses

Write
$$
p(x,y)=\frac{(x+y)(x+y+1)}2+y,\qquad
I(x,y)=2p(y,x),\qquad E(x,y)=I(x,y)+1,\qquad B_0(x)=E(0,x).
$$

The stack header is $B_0(c)=c(c+1)+1$. Let $G$ be the least set of numbers containing $0$ and all allowed row instances, closed under detachment from $x,E(x,y)$ to $y$. The row parameters are $a,b\ge0,c>0$. In the last physical row require $a>0$ as well. A postfix letter A, B, C or Z pushes $a,b,c$ or $0$. The operation `+` increments the top and `*` takes two consecutive arguments $u,v$ in written order to $I(u,v)$.

**The checked binary machine halts on the all-zero tape exactly when $2\in G$.** Here $2=I(0,1)$. Every row is a Horn sequent in numerical form. An atom is $I(x,y)$, and a sequent is either an atom or $E(u,v)$ with $u$ an atom and $v$ a sequent. Thus detachment is precisely removal of a proved first premise. The seed 0 has the form $I(0,0)$.

The verifier requires eight rows. Each row must parse with no underflow and leave exactly one result. The last row must contain C. The checker also verifies the launch, first observations and control paths specified below. Its two implementations use different control graphs and tape representations. The verifier identifies every instruction and its outgoing 50-cell word in both, checking both successors of a decrement.

## Connecting a selected program to its displayed schemata

The [schema expander](formulas.py) uses the numerical operations
$$
fx=I(x,f),\quad [x,y]=E(y,x),\quad Q(c)=[0,c],\quad H(c)=c\,0,\quad
T(x,y)=0[x,y],\quad D(x,y,t)=T([x,t],y).
$$
Application associates to the left. For the opening equation put $d=Q(c)$ and $s=T(d,Q(w))$. The replay prints $w$, the two readings that form $v$ and the right side $R$. When the right side is a pair, the replay also gives its other component $u$. The actual choices matter to the interpretation in set theory. The seven remaining schemata are common to every variant.

| Schema | Premises, in order | Conclusion |
|---|---|---|
| 1 | | $T(s,v)\sim R$ |
| 2 | | $D(c,b,ac)\sim D(c,b,ab)$ |
| 3 | | $[cb,ab]\sim[c,a]b$ |
| 4 | | $(ac)b\sim a(cb)$ |
| 5 | | $cb\sim(cH(c))([cb,a])$ |
| 6 | $b\sim c$ | $a\sim D(c,b,a)$ |
| 7 | $c\sim a$ | $Q(a)b\sim[c,b]$ |
| 8 | $c\sim a,\ b\sim a$ | $b\sim c$ |

The atom $x\sim y$ has code $I(x,y)$. For example the last row has code $E(I(c,a),E(I(b,a),I(b,c)))$. When all three names are 1 its code is 88,523. Detaching twice with the atom of code 8 gives 289 and then 8. The verifier checks the expression trees, the exact words and their physical order. Its [numerical tests](formula_tests.py) also evaluate the equations with direct arithmetic.

The guard on the last physical row is checked separately. In the table below the parameters are those of the original schema, before any reported exchanges. Every row always requires $c>0$. The indicated row alone has an additional restriction.

| Last schema | Additional restriction |
|---:|---|
| 8 | $a>0$. A and C may exchange roles since both are positive. |
| 7 | $a>0$. The unrestricted parameter $b$ stays in its original position. |
| 1 | $a>0$, or $b>0$ when A and B exchange roles in this last row. |

These cases are separate guarded calculi. The audit names the case that the selected table implements. Within the other seven rows, both A and B are unrestricted. Exchanging them consistently in any such row and permuting these seven rows preserve the available instances. The numeral 1 can also be written $Q(0)=E(0,0)$.

To justify the permitted changes of direction, write $xRy$ when the atom $x\sim y$ is provable. Row 5 at $a=b=c=1$ gives $rRs$ between positive names, in whichever direction was chosen. Use this twice in row 8 to get $rRr$. Row 6 then gives $xR D(r,r,x)$ for every $x$. The right endpoint is positive. For $x>0$ use the same edge twice in row 8 to derive $xRx$. These uses of row 8 satisfy even the stronger guard on its common target. Zero is reflexive by the initial fact. Given $xRy$ with $x,y>0$, row 8 applied to $xRy$ and $yRy$ gives $yRx$.

Both endpoints of rows 1–5 and the conclusion in row 7 are positive. A pair is odd, $T$ applies zero to a positive argument, and $I(x,y)$ is positive whenever either input is. In particular $ac$ and $cb$ are positive because $c>0$. Therefore the displayed proof of symmetry applies after any premises of these rows have been discharged. Rows 6 and 8 keep their directions. Grouping each row with its successive detachments, induction on proofs of atoms now gives exactly the same provable atoms under the permitted changes of direction. No additional inference rule is needed.

## From the table to arithmetic instructions

Start in state 0 at cell 0. State $n$, just beyond the $n$ working states, denotes halt. There is one transition into it, from state 44 reading zero. Both startup simulations check every tape cell at the checkpoint. One represents the set of marked cells and the other maintains two arbitrary-precision binary integers. The head has coordinate $-10$, state 127 and position 39 of the 50-cell controller window. The register order is O, T, R, B, C, L, S. W has yet to be installed.

| Address | Registers | Padding | $B_0(C)$ | First ten values of $c$ |
|---:|---|---:|---:|---|
| 342 | $(0,0,9,0,31,0,49)$ | 444 | 993 | 32 through 41 |
| 598 | $(0,0,9,0,30,0,49)$ | 443 | 931 | 31 through 40 |

The first 40 window bits are the complement of the 40-bit address in big-endian order. The remaining ten bits are `1000101011`. At a register call, the window starts with one. The [unary engine proof](Unary.md) shows that a selector performs its requested operation on arbitrary finite files in finite positive time. It returns on the first window bit in state 25 for success and 26 for a failed decrement. The leading one is preserved. Both transitions of states 2 through 32, 45 and 47 match the reference. The finite rewrites used in that proof are also directly replayed.

The [numeric verifier](check.py) constructs an indexed register program. The [second verifier](crosscheck.py) builds the same instruction graph by tying symbolic continuations. For each instruction and incoming window the simulation must produce its prescribed selector or halt exactly at the stop instruction. It may perform additional tests only on empty registers among the first seven. Such a decrement leaves the data unchanged and has a known return. Joins require the same outgoing window for a given instruction. Different instructions may share a window.

A support specifies which registers may be nonzero. The first verifier joins supports at a given instruction. The second visits individual supports, following both possibilities after a successful decrement, since the slot may become zero or stay nonzero. It also follows the failure branch when the slot is empty. Both check all incoming controller routes, including arrivals at previously handled instructions. The startup case of W is handled below. The unary laws and induction on the number of simulated instructions now give the register execution. An infinite register execution accounts for unboundedly many physical steps, so the table cannot halt in the middle of that simulation.

## Counting the controller obligations

A test is a decrement with a separate return on zero. The table counts actual instructions, omitting vacant numerical addresses inside a macro. The right column gives an example for the 192-letter program with $w=cb$, $v=T(T(d,a),b)$, $u=T(c(D(c,b,cb)),bv)$ and $R=[u,v]$.

| Part | Instructions each | Tests each | Example count |
|---|---:|---:|---:|
| Fixed control outside the word | 138 | 71 | 1 |
| Push A, B or C | 15 | 7 | 64 |
| Push Z | 10 | 5 | 20 |
| Binary star | 17 | 8 | 76 |
| Successor | 1 | 0 | 32 |

These multiplicities give 2,622 instructions, including 1,227 tests. There is one entry path, one success return per instruction and one failure return per test, giving $1+2622+1227=3850$ controller paths. The verifier computes the counts from the actual program, then compares the two implementations on every path's length and ordered list of extra failed tests. The number of distinct windows can vary with the wiring.

## From arithmetic instructions to commands

A stack entry $x$ followed by a tail of code $y$ is encoded by $p(x,y)$. A positive terminal entry distinguishes the hidden bottom from an empty stack. In the packing block let T start at $x$, L at $y$ and O at zero. The first pass puts $y$ into O and $x+y+1$ into T. Moving T to L, decrementing L once and resuming the count loop adds $x+y$ to O. Subsequent passes add $x+y-1$ down to zero. O therefore contains $p(x,y)$. The result is transferred once or twice to its destination, as prescribed.

Conversely, after consuming $n$ units during unpacking, the pair (L,O) is the inverse pair of $n$. Its step sends $(a+1,b)$ to $(a,b+1)$ or $(0,b)$ to $(b+1,0)$, each increasing the code by one. The final transfer returns O to the source. This gives the field extraction and push operations. In particular the star block produces $I(u,v)$ from a popped $u$ and the current top $v$.

For comparison with $C=h,T=z,B=u$, the program consumes one C and then one T repeatedly. If C empties before a T test fails, the program adds twice B to T while draining B, and drains T to zero. If T fails just as C becomes empty, B is moved into T. If C has surplus, the transfer again moves B into T, and the last C test consumes one more before retrying. On a retry both R and B are zero, the stack is restored by the push and star, and every further retry strictly reduces C. Thus comparison returns $u$ exactly for $h=z+1$, otherwise zero. B and C finish empty. Just before the comparison the B-push and star put $z=I(t,u)$ in T, with $t$ the previous top.

Write $(t,s,h,p_0)$ for top, remaining stack in top-first order, cache and accumulated parameter. Fetching a command uses $W=p(j,p(d,w))$ and leaves $w$. Put $b=p_0+d$. The three cases are as follows. For now, continue a run abstractly even after a hit is recorded.

* $M_d$ has $j=0$. Record a hit exactly if $h=2$, keep top $t$, set the parameter to $b$ and pop one stack entry into the cache.
* $D_d$ has $j=1$. Set the top to $b$ if $h=E(t,b)$ and zero otherwise. Set the parameter to zero and pop one entry into the cache. The observation internal to the command sees zero.
* $A_{d,k}$ has $j=k+2$. Save $t$ and form $B_0(h)$. Emit the $m$ rows in order for each of the $k+1$ successive triples $(k-r,b,h+r+1)$ with $0\le r\le k$. Write $F_1,\ldots,F_N$ for these outputs, where $N=m(k+1)$.

The last output $F_N$ contains $c=h+k+1$ as an input. Both operations dominate their arguments. Thus $c\le F_N<E(F_N,b)$, the comparison fails and precisely the potentially forbidden last instance is discarded. The new top and parameter are zero, the new cache is $F_{N-1}$ and the stack is
$$
[F_{N-2},\ldots,F_1,B_0(h),t]\mathbin{+\!+}s.
$$
It has gained $N$ entries. All other emitted instances satisfy their guards.

## Startup and the first W test

At the seven-register checkpoint the controller begins partway through the header. It forms $B_0(C)$ and generates ten blocks with $a$ falling from 9 to 0, $b=0$, and $c$ as tabulated above. The last output is discarded and the penultimate one becomes the cache. The first $10m-2=78$ outputs and the header sit on the old tail $[5,1,1]$ of code 49. No earlier operation in this part uses W. S is positive and the padding is positive.

The first W decrement on this seven-slot file creates an eighth slot holding zero, at the cost of one unit of S. This returns to the controller in state 25 with exactly the same window and alignment as after an ordinary successful decrement starting with the reduced S and $W=1$. The symbolic support check visits the request with precisely S, C and W nonzero, including its branch with W empty afterwards. That is the relevant branch since the computed first cache is positive and the reduced stack is nonempty.

The identity
$$
p(x,y)-1=p(x+1,y-1)\qquad(y>0)
$$
propagates the borrow through $10m-1=79$ entries, leaving tail $48=p(6,p(2,0))$. Every crossed entry increases by one. The command with cursor 1 is $D_0$, so the first cache is ignored for hit detection and the top becomes zero. Cursor 0 issues $M_0$ repeatedly. Both evaluators check that none of the $10m-1$ raised entries and the following 6 equals 2. In total there are 80 observations after the first comparison. The final 2 is popped with empty remainder. Reset occurs before a hit test and gives epoch 2 with cursor 2, hidden bottom 3 and cleared top, cache and parameter.

## Soundness and completeness of command sequences

Call a code safe if it belongs to $G$ or is obtained from a member of $G$ by finitely many applications of $B_0$. An even safe code belongs to $G$. Every odd generated code has even first premise, by the Horn grammar and induction on detachment. When $D_d$ succeeds against a generated sequent, the safe top matching its first premise is therefore generated. Detachment produces the new top. When the cache is an added header, success simply unwraps its safe argument, by injectivity of $E$. The other commands and a failed comparison preserve safety directly. This invariant covers all live entries except the hidden bottom, which is consumed by reset before it can be observed. Hence an actual hit implies $2\in G$.

For completeness call a sequence a builder for $x$ if it leaves top $x$, pushes the old top onto the old stack and clears cache and parameter for every input, given enough underlying stack to avoid reset. Let
$$
S=A_{0,0}M_0^{m-1}.
$$
Each sweep therefore costs 8 commands. A sweep $S$ gives top zero, cache $B_0(h)$, parameter zero and the old top pushed onto the stack. Thus $S S D_0$ builds zero at a cost of 17 commands, while $S D_h$ takes 9 commands and promotes the old cache $h$ to the top with the old top in cache and the old stack unchanged.

* For physical row $r$ ($1\le r\le m$) at $(a,b,c)$, first build zero. Issue $A_{b,a+c-1}$. There are $N=m(a+c)$ outputs and the target index is $i=m(c-1)+r$. The guards imply $i<N$. Issue $N-1-i$ copies of $M_0$, bringing $F_i$ into cache, promote it, then issue $i+1$ more copies of $M_0$. These consume $F_{i-1},\ldots,F_1$, the header and the saved zero. This leaves the desired top and exactly the input top above the input stack.
* To detach $y$ from $x$ and $E(x,y)$, build zero, then $E(x,y)$, then $x$. The stack now begins with $E(x,y),0,t$. The command $M_0$ moves the pending sequent to cache. The command $D_y$ sets the top to $y$ and moves the saved zero to cache, leaving $t$ on the input stack.

Induction supplies a builder for every member of $G$. A builder for 2 followed by $S M_0 M_0$ forces an observation of 2. An earlier observation already suffices.

## Why every required sequence occurs

Epoch $n$ starts with a hidden bottom $n+1$ beneath an empty ordinary stack. Whenever a pop exposes the empty remainder, reset consumes that bottom, installs bottom $n+2$, clears top and cache, retains the parameter and adds $n+1$ to the residual cursor. Write $t(x)$ for the second coordinate of the inverse pair of $x$. We have $2t(x)\le x$. A positive cursor therefore strictly decreases upon a fetch, and cursor zero drains the remaining stack. Every epoch ends in finite time if hits are ignored.

Let $r(x)$ be the residual cursor at reset from initial cursor $x$. Only stack lengths affect that instant. We have $r(x)\le t(t(x))$. If the first field $j\ge t(t(x))+2$, then $r(x)=0$, because $A$ immediately builds a stack of length $m(j-1)$ and the remaining positive cursor needs at most $t(t(x))$ fetches to reach zero.

The actual cursors satisfy $x_2=2$ and $x_{n+1}=n+1+r(x_n)$. Hence $n\le x_n\le2n$ by induction. For $k\ge3$ put
$$
a=k+3,\quad b=p(0,k),\quad N=p(a+b,0),\quad Q=p(a,b)=N+b.
$$
For $x\in[N,Q]$ the first field is at least $a$, the second at most $b$, and $t(t(x))\le k$ since $p(0,k+1)>b$. Thus $r(x)=0$ throughout this interval. Also $x_N\le Q$. Indeed $x_{N-1}\le2N$, whereas $t(t(z))>b$ forces $t(z)\ge p(0,b+1)\ge2(a+b)$ and then $z>2N$. The middle inequality follows from $4\le a<b$ and the pairing formula. So $x_N$ lies in the interval and $x_n=n$ for $N<n\le Q$.

Encode the desired command sequence by nesting the two fields of each command around terminal cursor 3. Its code $k$ is at least the length plus 3. At epoch $Q$ the first command is $A_{0,k+1}$ with remaining cursor $k$. It creates more stack entries than the entire sequence can consume. Consequently the sequence executes before reset, or the machine has already halted. This proves the converse and the claim. The [enumeration tests](enumeration_tests.py) check the row indices, observation timing and initial epoch recurrence on finite examples.

## Size of the finite witnesses

Here are elementary bounds for the two machine-to-calculus witness conversions. They concern ordinary finite executions and explicitly labelled derivations. They do not establish the separate comparison with the consistency of a set theory in elementary function arithmetic (EFA).

**From a run to a proof.** For a halting run of $t$ steps annotate each safe code with a derivation of its underlying member of $G$ and the number of added $B_0$ headers. The hidden bottom carries no such annotation. A new row gives an axiom node with its three parameters. Unwrapping a header decreases its count. Successful detachment against a generated code gives one inference node pointing to two earlier nodes. Zero uses the initial node. These are exactly the cases in the safety induction. At the hit, evenness forces the header count to vanish. There are at most $O(t+1)$ nodes because every command and emitted row takes a positive number of physical steps. Unary lengths are bounded by the visited tape length, and each unpacked component is at most the packed code. Consequently the annotations and proof with references to earlier lines have elementary size in $t$. Unfolding references into a tree costs at most an additional exponential.

**From a proof to a run.** Let $B\ge 2$ bound the line count, numerical codes and all row parameters of the proof. Unfolding binary inferences produces at most $2^{B+1}$ nodes. Each row builder costs $27+8(a+c)$ commands, a detachment costs 19 in addition to its two builders, and the final observation costs 10. Thus the commands number at most
$$
L=(27+16B)2^{B+1}+10.
$$
Every field is bounded by $2B+1$. Pairing two inputs at most $z\ge2$ gives at most $4z^2$. The nested cursor therefore satisfies $k\le (4(2B+4))^{2^{2L}}$. The selected epoch $Q$ above is polynomial in $k$.

In each epoch through $Q$ the initial cursor is at most $2Q$. At most $2Q$ commands have positive cursor, each adding at most $16Q$ stack entries. Once the cursor reaches zero, at most $32Q^2+1$ further commands drain the stack and reset. In all, $U=Q(32Q^2+2Q+2)$ commands suffice after the fixed startup.

To bound the data, first treat the stack as a list. Start with a bound $M_0=2Q+8$ on the fields and individual values. In a single command the new parameters and row inputs are at most twice the old bound $M$. The row expressions have fixed size and each constructor sends arguments bounded by $z\ge2$ to at most $z^5$. The successive triples use $h+r+1$ directly, so the outputs of one row are never inputs of the next. For word length $W$, the bound $M^D$ with $D=2\cdot5^{W+3}$ thus covers a whole command and the possible reset. All individual values are at most $M_*=M_0^{D^U}$. Even during evaluation the stack length is at most $32Q^2+W+8$, allowing for the bottom, header, saved values and temporary postfix stack. Its packed value is bounded by
$$
V=M_*^{5^{32Q^2+W+8}}.
$$

The transfer, pairing and unpacking loops use a polynomial number of unary operations in their arguments by the block descriptions above. Each command emits at most $16Q$ rows. The comparison can retry at most the incoming cache value plus one times. After the first retry its B is zero, so later retries cannot grow the payload. Thus the total number of register instructions and all intermediate register values have polynomial bounds in $V,U,Q$ for the fixed program. The controller has checked finite path lengths. The unary proof uses linear scans and a fixed number of nested block loops, with padding increasing by at most one per register instruction. Its physical step count is also bounded by a polynomial in these quantities. The displayed bounds use a fixed number of levels of exponentiation in $B$.

This is a mathematical size argument. The Python replay checks the finite transition and compilation facts used above. An internal EFA derivation would also require a chosen coding of computations and proofs, bounded inductions for the simulations and formal treatment of the consistency transfer. No such end-to-end formalization is asserted.

## Provenance

This argument adapts the [Fusion bridge](https://github.com/wlad-svennik/notes/blob/main/fusion/engine/Bridge.md) and [unary engine](https://github.com/wlad-svennik/notes/blob/main/fusion/engine/Unary.md) to the two launches and the eight-row calculus. The [Z150 proof](../proof/) instantiates the shared machine verification with this literal table and proves the set-theoretic equivalence in Lean.
