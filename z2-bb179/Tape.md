# From the blank tape to the sixteen rules

R. Gutin · 19 December 2026

**Theorem.** Starting on the all-zero two-way tape in state 0, the 179-state table halts exactly when the displayed program generates 2. The companion paper proves the logical calibration. Run python3 -B replay.py in the decoder directory for the finite checks.

## 1. Codes and formulas

Put
\[
 P(x,y)=\frac{(x+y)(x+y+1)}2+y,\qquad
 I(x,y)=2P(y,x),\qquad E(x,y)=I(x,y)+1.
\]
Thus \(P\) enumerates diagonals, moving from \((x+1,y)\) to \((x,y+1)\) and from \((0,y)\) to \((y+1,0)\). Write \(P^{-1}(n)=(\alpha(n),\beta(n))\). Use \(\sigma([])=0,\ \sigma(x::s)=P(x,\sigma(s))\) for stacks, with the top first. Juxtaposition means \(I\), associated to the left. Write \(h^+(x)=E(0,x)\) for a temporary header, distinct from the map H in the paper. Use \(F_i\) for row i of the following exact postfix program in emission order, starting with index 1.

~~~
 1  ZCB*+*ZC*ZB**+*
 2  Z+CB*+AB**+*Z+CB*+AC**+**
 3  BC*AB*AC***+
 4  CZZZ+**+CB*+**
 5  Z+ZZ+**
 6  CA*+B*CB*AB**+*
 7  CA*CB*AB**+*+
 8  AZ+CC*+A*+**
 9  ZCZ**+B*CB*+*
10  ZAZ*+*+C*ZACZAC**+*+***
11  ABC**AB*C**
12  AZC**Z+ZAZ*+*+ZC**+**
13  ZZ+ZAZ*+*+C*Z*+ACB*+**+**
14  ZZ+CB*+Z*+**
15  ZZ+Z+**+CB*+*B*
16  CA*CB*+AB*+**+
~~~

The letters A, B, C, Z push a, b, c, 0. A star combines its two arguments by I and a plus increments its argument. Let \(\mathcal G\) be the least subset of natural numbers containing 0 and all row values with \(a,b\ge0,c>0\) (also \(a>0\) for row 16), closed under detachment from \(E(u,v)\) and \(u\) to \(v\). In formula position even numbers are atoms and odd numbers are implications.

**Why headers cannot cause a false positive.** Call a numerical formula Horn if it is even or has the form \(E(e,z)\) with e even and z Horn. All rows have that form. Detachment preserves it by unique decoding, so every generated formula is Horn. Call a number safe if it is generated or obtained from a generated number by finitely many applications of \(h^+\). Every even safe number is generated. If \(E(u,v)\) and \(u\) are safe, then \(v\) is safe. Indeed, a header case gives this immediately by unique decoding. In the generated case, Horn form makes \(u\) even, hence generated, and detachment applies. We will only accept an even cache.

## 2. A list program

A data state \((t,s,h,p)\) consists of top, stack, cache and offset. Write \(\operatorname{feed}(t,l)=(t,\operatorname{tail}l,\operatorname{head}l,0)\), taking empty head as zero and empty tail as empty. A manual command tests the old cache for 2 before advancing. Define
\[
 B(a,b,c)=
 \begin{cases}
 [F_{15},\ldots,F_1](a,b,c)&a=0,\\
 [F_{16},\ldots,F_1](a,b,c)&a>0,
 \end{cases}
 \qquad
 \mathcal B(h,b,k)=\mathop{\mathrm{concat}}_{a=0}^{k} B(a,b,h+k-a+1).
\]
The order is the order in which the formulas will be popped. Its length is \(16k+15\). In the following definitions \(v=p+d\).

| Command | Result | Accepts when |
|---|---|---|
| \(M_d\) | \(\operatorname{feed}(t,s)\) with offset v | \(h=2\) |
| \(D_d\) | \(\operatorname{feed}(v,s)\) if \(h=E(t,v)\), otherwise \(\operatorname{feed}(0,s)\) | Never |
| \(A_{d,k}\) | \(\operatorname{feed}(0,\mathcal B(h,v,k)\mathbin{+\!\!+}[h^+(h),t]\mathbin{+\!\!+}s)\) | Never |

The letter D in a command means conditional detachment. The subscript d is a nonnegative integer. The stack grows by \(16k+16\) under A. The other commands delete at most one entry. Acceptances may be recorded while continuing the abstract program. Its first acceptance is the relevant one.

**Soundness.** If the top, stack entries and cache start safe, they stay safe. Manual steps and A are immediate, and D uses closure of safety under detachment. Acceptance therefore implies \(2\in\mathcal G\).

**Uniform completeness.** Every generated x has a fixed word \(C_x\) that sends *every* input \((t,s,h,p)\) to \((x,t::s,0,0)\). The following constructions prove this by induction. Juxtaposition of commands means execution left to right.

- The sweep \(U=A_{0,0}M_0^{15}\) leaves \((0,t::s,h^+(h),0)\). Fifteen manual pops suffice because the first popped row 15 is already in the cache. The word \(Z=U U D_0\) gives \((0,t::s,0,0)\). Use \(C_0=Z\).
- Whenever the cache is x, \(U D_x\) exchanges top and cache, resetting the offset and preserving the stack. This uses the retained header \(h^+(x)\).
- For a row \(x\in B(a,b,c)\), put \(k=a+c-1\). Then \(\mathcal B(0,b,k)=l\mathbin{+\!\!+}[x]\mathbin{+\!\!+}r\) for suitable lists l and r. Use
  \[
    C_x= Z\, A_{b,k}\, M_0^{|l|}\, U D_x\, M_0^{|r|+2}.
  \]
  After the first group of manual pops the cache is x and the remaining stack is \(r\mathbin{+\!\!+}[h^+(0),0,t]\mathbin{+\!\!+}s\). The exchange puts x on top. The final manual pops expose the saved zero.
- From \(E(u,v)\) and u use \(C_v=Z\, C_{E(u,v)} C_u M_0 D_v\). The manual pop loads the implication, and the successful detachment sets the top to v and loads the saved zero.

If \(2\in\mathcal G\), the word \(C_2 U M_0 M_0\) accepts on every input. The first final manual command places 2 in the cache, so the second accepts unless the machine has already accepted.

## 3. The schedule really executes every needed word

The command cursor x encodes two fields. Compute \((j,b)=P^{-1}(x)\) and \((d,r)=P^{-1}(b)\). Tags 0 and 1 specify \(M_d,D_d\), and \(j=k+2\) specifies \(A_{d,k}\). The next cursor is \(r=\beta^2(x)\). Conversely a command \((j,d)\) prepended to r has code \(P(j,P(d,r))\).

There is a bottom marker separate from the data stack. In epoch \(n\ge2\), the physical stack is \(\sigma(s\mathbin{+\!\!+}[n+1])\), which is positive even when s is empty. At the start, \(t=h=0,\ s=[]\), with any offset p and cursor \(x_n\). The first epoch has \(x_2=2\) and \(p=0\). Continue through the first M or D that finds s empty, including that command. Physically it pops the marker \(n+1\), after testing if applicable, and leaves zero stack code. A refill then sets the top and cache to zero and the new marker to \(n+2\), retains the resulting offset and sets
\[
 x_{n+1}=n+1+R(x_n),
\]
where \(R(x)\) is the remaining cursor at epoch end. Thus the marker is never itself tested. Only the stack length and cursor govern when an epoch ends.

Since \(2\beta(z)\le z\) for every z, a positive cursor strictly decreases on a command. A zero cursor supplies repeated \(M_0\). Every epoch is finite and nonempty. We have
\[
 0\le R(x)\le\beta^2(x),\qquad
 \alpha(x)\ge\beta^2(x)+2\quad\Longrightarrow\quad R(x)=0 .
\]
For the implication, the first A produces at least \(\beta^2(x)\) stack entries. Before the end, each further command can remove at most one while a positive cursor drops by at least one. There is room to reach cursor zero.

Here is the synchronization argument, including a bound on the residual cursor. First \(n\le x_n\le2n\) by induction, using \(R(x)\le x/4\). For any integer \(k\ge3\) let
\[
 a=k+3,\quad b=P(0,k),\quad m=P(a+b,0),\quad Q=P(a,b)=m+b.
\]
Then \(b>a,\ b\ge9\). Whenever \(m\le z\le Q\), the diagonal enumeration gives \(\alpha(z)\ge a,\ \beta(z)\le b\). Hence \(\beta^2(z)\le k\), so \(R(z)=0\).

We have \(x_{m-1}<2m\) and \(\beta^2(x_{m-1})\le b\). Otherwise
\[
 \beta(x_{m-1})\ge P(0,b+1)\ge 2(a+b),
\]
where \(P(0,b+1)=(b+1)(b+4)/2\ge4b\). Applying the lower bound \(P(0,\beta(x_{m-1}))\le x_{m-1}\) gives \(x_{m-1}>2m\), impossible. Thus \(m\le x_m\le Q\). The zero residue on this entire band gives \(x_{m+1}=m+1\) and then \(x_Q=Q\) by induction.

To deliver any word w, serialize it from the end using terminal cursor 3 and the prepending operation above. The resulting integer k is at least \(3+|w|\), because each prepending strictly increases a positive cursor. At epoch Q the first command is \(A_{0,k+1}\), leaving exactly cursor k. Its stack growth exceeds \(|w|\), so the whole word runs before the marker can intervene. Apply this to the universal accepting word of Section 2. Conversely each epoch starts with safe data and acceptance within it implies generation of 2. This proves the equivalence for the scheduled abstract program.

## 4. Register implementation

The checker builds a program in the fixed slot order O, T, R, B, C, L, S, W. A row \((X,y,n)\) decrements X if positive and goes to y, otherwise goes to n unchanged. If n is omitted the row increments X and goes to y. All numbers in this section are **register instruction labels**, distinct from physical machine states.

At label 8 the registers T, S, C, B, W hold the top, stack code, cache, offset and cursor. O, L and R are zero. The program is defined literally in `compile_rows`. The following invariants verify the building blocks for arbitrary natural inputs.

- A two-row move drains the source, adding to the destination. A three-row duplicate does the same with two destinations, adding twice if they coincide. Each iteration decreases the source.
- For unpairing X, O and L start at zero. Every consumed unit of X changes the pair \((L,O)\) by \((l+1,o)\mapsto(l,o+1)\) or \((0,o)\mapsto(o+1,0)\). This is exactly the diagonal successor. At exhaustion the program moves O back to X, leaving L as the first coordinate, X as the second, O zero.
- Pairing adds \(P(t,l)\) to O and clears T and L when they start at \(t,l\). The first increment of T and the following loop add l to O and move \(t+l+1\) into L. Each further positive test of L reduces it by one, then adds the new L to O while restoring that new L. These passes add \(t+l,t+l-1,\ldots,0\). The total added is \(P(t,l)\).
- Saving moves S to L, pairs T with L and moves O to S. Loading a variable then duplicates it to L and T and restores it from L. Thus Z pushes zero and A, B, C push R, B, C respectively, preserving each input. The star unpairs S, forms \(P(T,L)\) and doubles the result into T. This computes \(I(\text{previous stack head},T)\), in the stated order. A plus increments T. Each of these operations starts and finishes with L and O zero.

Use the literal instruction graph from check.py. A push occupies 11 labels for Z or 16 for a variable, a star 18 and a plus 1. Induction on each postfix tree gives its arithmetic value on top with the previous top pushed. A whole block puts \(F_{16}\) on top and the preceding rows in reverse order above the saved top.

**Dispatch and comparison.** Labels 8–27 perform the two cursor extractions from Section 3 and add d to B. If the first tag is zero, label 28 goes to observation. If the tag is one, the two tests enter comparison with R zero. For a larger tag they enter the header with R equal to k.

At label 89009 the load of B and star compute \(T=I(t,v)\) without disturbing S. Starting at 89044, test C first and then T in alternation. If the incoming C is exactly \(T+1\), the first failed T test occurs with C zero. The routine copies B to T, leaving B zero, and exits through 89049 to 89071 with C zero. If C was smaller, a failed C test sends control to 89046. There B is emptied, adding twice its old value to T via 89047 and 86000, and further tests drain T. At exit C, B and T are all zero. If C was larger, the copy of B to T leaves a positive remainder in C. The test at 89049 consumes one unit of this remainder and returns through 29, where R and B are zero. This comparison now computes \(I(T,0)\). Every retry leaves B zero, and any *further* retry strictly decreases C. Thus the process terminates even if the newly formed T grows. With B already zero all final results after a retry have T zero. In every case C and B have been cleared and the new top is v exactly on a match \(h=E(t,v)\), zero otherwise.

**Batch.** The header forms \(h^+(h)\) on top, preserving the old top underneath it. Label 89800 increments C, then the code at 30 emits a block with parameters \((k,v,h+1)\). Label 85000 decrements R on success and goes back to 89800 for another block. Thus the last block has \((0,v,h+k+1)\). Its last row is compared, never stored in a subsequent block. Writing \(c=h+k+1\), the comparison cannot succeed, since
\[
 c\le F_{16}(0,v,c)<E(F_{16}(0,v,c),v).
\]
Here the final row contains c and both coordinates of I and E are bounded by the result. We obtain top zero with exactly \(\mathcal B(h,v,k)\) above the header and saved top, as prescribed. In particular the exclusion of row 16 at \(a=0\) has an operational reason.

**Observation and refill.** The three C decrements at 89071–89073 accept only on positive, positive, zero. A direct manual command thus accepts precisely at cache 2. Both routes through comparison arrive with C zero, so cannot accept there. Otherwise 89077 drains C and 89078–89087 pop the stack into C. Label 0 checks S. A positive S is restored via O and control returns to 8. At S zero, T is cleared, then the loop through 3–5 adds the popped value C to W while loading \(C+1\) into T and clearing C. The final pairing sets \(S=P(C_{\rm old}+1,0)\) and clears T, with B retained. This is the marker refill of Section 3. There is no unaccounted halt in any of these loops.

## 5. Startup and the single installation

The initial tape reaches label 89111 with seven registers
\[
 (O,T,R,B,C,L,S)=(0,0,9,0,30,0,49).
\]
The tape proof below justifies this boundary. The physical W slot is still absent. Label 89111 enters the header after its initial save. T is zero already. Forming \(h^+(30)\) and executing the ten blocks with \(a=9,8,\ldots,0\) and \(c=40-a\) uses only the seven installed slots. B is zero. Comparison clears the top and the observer pops \(F_{15}(0,0,40)\) into C. All of this terminates by Section 4.

Write \(l\) for the payload list left on the stack above the initial tail. It consists of \([F_{14},\ldots,F_1](0,0,40)\), followed by the nine full blocks with \(a=1,\ldots,9\) and \(c=40-a\) in that order, then the header \(h^+(30)\). Its length is \(14+9\cdot16+1=159\). Every entry exceeds 1. Each emitted row contains a positive subterm (c or 1), and its outermost I or E therefore exceeds 1. The header has positive argument. Directly \(\sigma([5,1,1])=49\), so the remaining stack \(S=\sigma(l\mathbin{+\!\!+}[5,1,1])\) is positive. Label 0 restores it and transfers control to 8.

The first instruction at label 8 is a decrement of W. On the short file its effect is special. The tape operation appends W with value zero while reducing S by one, and reports success. Section 6 proves this operation under exactly the needed positive padding and S hypotheses. This reaches the same next boundary as the ordinary instruction at 8 from a full file with W set to 1 and S already reduced. It suffices to analyze that artificial starting state.

For \(y>0\), \(P(x,y)-1=P(x+1,y-1)\). Also \(\sigma([6,2])=48\). By induction from the tail,
\[
 S-1=\sigma\big((l+1)\mathbin{+\!\!+}[6,2]\big),
\]
where addition on l acts entrywise. The first cursor 1 supplies \(D_0\), so the exposed row 15 is never manually tested. After that the cursor is zero. Exactly 160 entries before the final 2 are popped, all different from 2. The manual test is *before* the pop. When the final 2 is popped, S becomes zero and the refill immediately consumes this 2. This yields top, offset and cache zero, \(S=P(3,0)\) and W equal to 2. That is the start of epoch 2. Thus no startup event can produce a spurious acceptance.

## 6. Unbounded unary registers on the tape

Let \(\rho_q(l,r)\) mean state q with left ray l starting at the immediate left neighbor, and right ray r starting at the head. Each ray is written nearest first and padded by zeros indefinitely. Let \(\lambda_q(l,r)\) be the same tape with the head one cell farther left. Tape translations do not affect the result. A physical file with register values V has left ray
\[
 1^p 00 F(V),\qquad
 F([])=\epsilon,\qquad F(v::V)=1^{v+1}0 F(V).
\]
On the right the 50-cell window begins with 1 at a register call. Write its beginning as \(1r\), allowing an arbitrary continuation r.

**Local computations.** The verifier checks that states 7 through 24 and 47 scan left over ones, and states 6, 25 and 26 scan right over ones. A zero in states 7 through 24 is passed left unchanged, decreasing the state by one, except that 7 goes to 47 and 16 goes to 3. It also verifies the following table. Each displayed short binary word is in ordinary left-to-right tape order. Positions start at zero, −1 denotes the cell just before the word, and the length denotes the cell just after. Every read and write stays in the word, so these identities hold with arbitrary surroundings.

| Line | Start state | Position | Before | Steps | End state | Position | After |
|---:|---:|---:|---|---:|---:|---:|---|
| 1 | 47 | 0 | `0` | 1 | 2 | −1 | `1` |
| 2 | 2 | 0 | `11` | 1 | 47 | −1 | `01` |
| 3 | 6 | 0 | `00` | 2 | 26 | 2 | `00` |
| 4 | 6 | 0 | `01` | 3 | 6 | 1 | `01` |
| 5 | 3 | 1 | `01` | 3 | 6 | 2 | `01` |
| 6 | 3 | 1 | `11` | 7 | 5 | 2 | `10` |
| 7 | 2 | 1 | `001` | 2 | 5 | 3 | `010` |
| 8 | 5 | 1 | `01` | 5 | 5 | 2 | `10` |
| 9 | 5 | 1 | `001` | 4 | 5 | 3 | `010` |
| 10 | 5 | 1 | `0001` | 4 | 25 | 3 | `0011` |
| 11 | 25 | 0 | `01` | 2 | 25 | 2 | `01` |
| 12 | 25 | 0 | `001` | 9 | 25 | 3 | `001` |
| 13 | 3 | 0 | `001` | 4 | 25 | 2 | `010` |

Write \(\leadsto\) for a finite sequence of transitions. For any finite register list V we first show
\[
 \lambda_2(F(V),1r)\ \leadsto\ \rho_5(010 F(V),r).
\]
For an empty V, use line 7 with the blank cells to the left. If \(V=v::V'\), line 2, a left scan over v ones and line 1 give \(\lambda_2(F(V'),1^{v+1}01r)\). Apply induction, then line 8 v times and line 9 once. These give precisely the stated left ray.

**Selected slot.** Number registers from zero in file order. To increment slot j, start in \(\lambda_{8+j}\) at the file boundary. To test and decrement it, use \(\lambda_{17+j}\). Scanning through padding, the two zeros, and j earlier blocks leaves the head at the first one of the selected block in state 47 or 3 respectively.

- For increment, \(\lambda_{47}(F(v::V),r)\) scans over \(v+1\) ones and uses line 1, giving \(\lambda_2(F(V),1^{v+2}r)\). The preceding induction and \(v+1\) applications of line 8 yield \(\rho_5(0F((v+1)::V),r)\).
- For a positive decrement, \(\lambda_3(F((v+1)::V),r)\) uses line 6 to give \(\rho_5(0F(v::V),r)\).
- For a zero decrement, \(\lambda_3(F(0::V),r)\) uses line 5 to give \(\rho_6(F(0::V),r)\).

On return, a previously crossed block of value w appears on the right as \(01^{w+1}\). In state 5, line 9 followed by w uses of line 8 transfers it back to the left, preserving one extra zero in front of the left ray. In state 6, line 4 and a right scan simply transfer it. For the double separator, line 10 in the success case consumes the extra zero and provides one additional padding bit. Line 3 in the zero case leaves the padding intact. A right scan over the old padding completes the return. Thus arbitrary-length files are updated correctly with unchanged window. State 25 denotes success with padding \(p+1\), state 26 a failed decrement with padding p. The proof applies to both seven and eight slots when the selected slot exists.

**Installing W.** With seven slots, \(S=s+1\) and \(p\ge1\), selector 24 requests the absent eighth slot. After crossing S the state is 3 and the head is on the blank just past its far separator. The local right ray starts \(001^{s+2}\). Line 13 creates a left block \(10\) for W of value zero and leaves right prefix \(01^{s+1}\), the reverse of the new S block. Each such reversed block is crossed by state 25, using line 11 and a right scan. Line 12 and the remaining padding scan return in state 25 with padding p and the original window. Thus the short-file instruction installs W at zero and reduces S by one, as used in Section 5. The positive padding condition is maintained from the initial 443.

## 7. Finite control and the blank tape

The checker parses all 358 actions, verifies the single terminal edge `44 0 0 L 179` and checks graph accessibility. The full SHA-256 of the source is

`5fe6ab12ecd8864b61a9fce2d045caa01ae05f60a1268ffd3491b5b2e059ad34`.

A separate simulation from the blank tape, using a set of marked cells, reaches state 127 after 432,108 steps at absolute head coordinate −10. Its left file is exactly the short file specified in Section 5 with padding 443. The window starts at coordinate −49. Its cells in increasing order are the bitwise complement of 598 in 40 bits, most significant first, followed by `1000101011`. The head is at index 39. The right continuation beyond this window is `001` and then blank. The checker compares both full rays. There is no earlier halt.

Here is why the remaining finite check proves all controller transitions, independent of the register sizes.

1. Associate a set of guaranteed-zero slots to each instruction label. The seed has zero O, T, B, L and a formal zero W. An increment removes the slot from the set. A successful decrement preserves the set and is possible only outside it. A failed decrement adds that slot. At a join take the intersection. The procedure `masks` terminates because each label is discovered once and its set can only shrink. The checker verifies the resulting implications on every allowed edge.
2. For each nonterminal label p, associate a 50-cell window \(U_p\) beginning in 1 at the moment its selector enters the file. A phase starts either at the blank-tape checkpoint or from a return state 25 or 26 at the beginning of a predecessor window. It scans the table until a halt or a left exit. Every inspected cell must be in the window. A left exit must have the requested selector and window, or be a decrement of a slot guaranteed zero at that point and of index below seven. Such an auxiliary test is a genuine failed decrement by Section 6, even on the short file. Resume the scan in state 26 with that same window. A halt must be precisely the expected terminal destination.
3. The checker uses a queue. It checks the initial phase and **every allowed return from every register instruction** against these fixed windows. It checks 4,695 phases, comprising startup and 3,199 success and 1,495 zero returns. There are 59 auxiliary decrements and one terminal scan. The maximum sum of scans in one phase is 333. These finite counts exclude the variable-length file operations. The 3,199 instructions share some windows. The label and window are used jointly.
4. The special installation at label 8 returns by its success edge to 9. Its zero assertion at 8 is R alone, preserved by reducing S and creating W. Consequently the success phase is exactly the already checked one. The full-file execution with artificial \(W=1\) and \(S\) reduced would have identical registers and window there. Its padding may differ by one, which is immaterial because all later operations work with arbitrary padding.

Induction on register instructions now supplies the exact tape execution at every boundary. Before installation, only the first seven slots and their auxiliary tests are used. Installation occurs once, then the ordinary eight-slot proof applies. Every nonterminal instruction takes a positive, finite number of table steps. Hence an infinite register computation gives unboundedly many nonterminal physical times, while acceptance gives a finite physical halt. Together with Sections 1–5 this proves the theorem.


## Attribution

This tape proof adapts R. Gutin's NF_Fused98_Search/exact98/Argument.md, using the register logic and diagonal schedule of the [NF130 package](https://github.com/wlad-svennik/notes/tree/main/nf-bb130). The controller check descends from nf-axcount-bb138/proof/standalone.py. The number of rows, sweep, stack size, labels, startup, control graph and table have been specialized to this program. The proof uses no consistency assumption about NF.
