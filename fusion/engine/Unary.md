# Unary engine proof

R. Gutin · Fusion for PA, Z₂ and ZF

This is a direct argument for the engine laws used in `Bridge.md`. It follows the local rewrites and block inductions in the earlier proof modules `Local`, `Blocks`, `Route` and `Install`. The script `crosscheck.py` compares all the engine transitions with that earlier table.

## Encoding and head convention

Fix an edge between tape cells. Write $R_q(l,r)$ if the head is on the right cell of that edge and $L_q(l,r)$ if it is on the left cell. Each string is written from the edge outwards, so the nearest symbol comes first on each side. For any bit $b$ we have $L_q(bl,r)=R_q(l,br)$. Unwritten cells are zero. Define

$$B(v)=1^{v+1}0,\qquad F(v_1,\ldots,v_n)=B(v_1)\cdots B(v_n),\qquad \overline{B}(v)=0\,1^{v+1}.$$

The register file is on the left in the form $1^p00F(v_1,\ldots,v_n)$, and the controller on the right starts with $1r$. The entry for slot $j$ (numbering from zero) is $L_{8+j}$ for increment and $L_{17+j}$ for decrement. The return is $R_{25}$ for success and $R_{26}$ for a zero test that fails to decrement.

## Finite rewrites

Here $l,r$ are arbitrary continuations. Each row can be checked by reading the indicated number of transitions in the literal table. The head sees only the displayed bits during those transitions.

| Source | Result | Steps |
|---|---|---:|
| $R_{47}(l,0r)$ | $L_2(l,1r)$ | 1 |
| $R_2(l,11r)$ | $L_{47}(l,01r)$ | 1 |
| $R_6(l,00r)$ | $R_{26}(00l,r)$ | 2 |
| $R_6(l,01r)$ | $R_6(0l,1r)$ | 3 |
| $R_3(0l,1r)$ | $R_6(10l,r)$ | 3 |
| $R_3(1l,1r)$ | $R_5(01l,r)$ | 7 |
| $R_2(0l,01r)$ | $R_5(010l,r)$ | 2 |
| $R_5(0l,1r)$ | $R_5(01l,r)$ | 5 |
| $R_5(0l,01r)$ | $R_5(010l,r)$ | 4 |
| $R_5(0l,001r)$ | $R_{25}(100l,1r)$ | 4 |
| $R_{25}(l,01r)$ | $R_{25}(10l,r)$ | 2 |
| $R_{25}(l,001r)$ | $R_{25}(100l,r)$ | 9 |
| $R_3(l,001r)$ | $R_{25}(10l,0r)$ | 4 |

States 6, 25 and 26 scan right across ones. States 7 through 24 and 47 scan left across ones. In particular the two rewrites for carrying in state 5 give, by induction on $v$,

$$R_5(0l,\overline{B}(v)r)\longrightarrow^* R_5(0B(v)l,r).$$

This first crosses the separator and one following bit, then carries the zero through the other $v$ ones. Likewise for $q=6,25$ we have

$$R_q(l,\overline{B}(v)r)\longrightarrow^* R_q(B(v)l,r).$$

## Operation at the selected block

Decrement starts at $L_3(B(v)l,r)$. The two local cases of $R_3$ distinguish $v=0$, leading to $R_6(B(0)l,r)$, from $v>0$, leading to $R_5(0B(v-1)l,r)$.

For increment we first prove, for every remaining list $u$ with blank cells beyond it,

$$L_2(F(u),1r)\longrightarrow^* R_5(010F(u),r).$$

When $u$ is empty the blank supplies two zeros, giving the displayed two-step rule for $R_2$. For $u=v::w$, the first transition uses $R_2$ on 11 and goes to state 47. Scanning $v$ ones left and filling the separator reaches

$$L_2(F(w),1\,1^v01r).$$

Apply the induction hypothesis, carry through $v$ ones in state 5, then use its four-step rule on 01. This proves the claimed suffix transformation. Now $L_{47}(B(v)F(u),r)$ scans $v+1$ ones and fills the separator, reaching $L_2(F(u),1\,1^{v+1}r)$. Apply the suffix transformation and carry through $v+1$ ones. The result is $R_5(0B(v+1)F(u),r)$.

## Selection and return

In the two selector chains, reading a zero moves left without changing the symbol, reducing the state by one except that state 7 enters 47 and state 16 enters 3. Starting from the designated selector, scan the padding, cross the two zeros and skip $j$ complete blocks. This reaches state 47 or 3 exactly at the selected block. Every skipped block is now seen in the reverse form $\overline{B}(v)$ on the right. The return rules above put them back in order. Let $F'$ be the resulting file. On success, the machine now has $R_5(0F',00\,1^p1r)$. The four-step exit moves to state 25 with one extra padding bit. On failure it has $R_6(F',00\,1^p1r)$, and the two-step exit moves to state 26 with padding unchanged. Both scan $p$ ones and finish on the leading controller bit. The controller word is unchanged. These operations take finite positive time for every finite file in range.

## Installing the eighth register

Take seven slots with final value $s+1$ in S and $p>0$. Selecting the missing eighth slot in state 24 scans beyond the last block. State 3 sees a blank, followed to the right by the last separator and $s+2$ ones. Its four-step rule on 001 reaches $R_{25}(10,0\,1^{s+1}r')$, where $r'$ contains the other reversed blocks, delimiter, padding and controller. Crossing the reversed block in state 25 gives $R_{25}(B(s)B(0),r')$. Return through the other blocks, pass the double separator together with the first padding bit in nine steps, then scan the remaining $p-1$ padding bits. This returns to the controller in state 25 with S reduced by one, W zero and padding unchanged. The startup calculation in `Bridge.md` checks the two required inequalities.
