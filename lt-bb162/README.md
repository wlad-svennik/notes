# LT162 • two fewer states than LT164

20 December 2026

This is a candidate improvement to [E. Glazer's LT164](https://github.com/elliotglazer/busy-beaver/tree/2c0f7ee79d7db21385360dde2bff2daa8ef43c1f/research-notes/lt164-20261219). The argument below gives the changes needed in that paper and its evidence archive. It relies on their unbounded proofs. The finite checks passed. There is no end-to-end formal verification or claim of minimality.

The 217-letter program is byte-for-byte identical to [LT163](https://github.com/wlad-svennik/notes/tree/b8c3617fc2e1c1f2c065c27633ebdc88f545fa07/lt-bb163). The additional saving comes from sharing one more physical decoder state. R. Gutin’s machine uses the same eleven rules and the same blank-tape launch as LT163.

Write LT for unbounded first-row periods in the classical Laver tables, T for IΣ₁ + LT, and U for the paper's PRA(q), with relative recursion, quantifier-free induction and the least-witness axioms. The intended result is that PRA proves blank-tape divergence equivalent to Con(T). At the EFA level the equivalence is with Con(U), and Con(T) implies divergence. The distinction in §7 of LT164 remains. Assuming Con(T), the same numerical Busy Beaver exclusion would start at 162 for T and for the theories covered by the transfers of §8, including ZFC with a huge cardinal. This does not give an I3 bound.

## Replay

Run `python3 -B verify.py` inside this directory with Python 3.10 or later. It checks the formulas, rebuilds the table from the layout, checks exact startup and explores the controller returns. It also checks file identities and finite samples. The table uses fields for state, read bit, written bit, direction and destination. Start at state 0 on a two-way infinite blank binary tape. States 0–161 work. State 162 halts. The sole halt edge is `44 0 0 L 162`.

For a separate replay, unpack the original LT164-evidence.zip from the link above. Run `python3 -B second.py /path/to/LT164-evidence` with a trusted copy. It checks the input script hashes, adjusts the launch constants in a temporary copy and uses the original coverage and independent positivity checks. The script compares every byte of sites.tsv. The original formula whitelist is specific to LT164. The new formulas are checked independently in verify.py. The second run is recorded in cross-check.log.

## Why the same theory should be obtained

Use the notation in LT164 §§3–6. Let I(x,y)=(x+y)(x+y+1)+2x, E=I+1, f[x]=I(x,f), T_c=I(c,0), J_c=E(c,0). Only the first row changes. In both places replace h=J_c[c] by h=T_c[0]. The substring CCZ*+* becomes ZCZ** twice. There are 217 letters instead of 219. All other formulas, the order, the guards, the seed, the detachment rule and the alarm I(0,1) are unchanged.

**From a numerical alarm to a U-refutation.** In the finite language of transfer/Ordinary.tex, let the fresh parameter w_c enter at index T_c for each c>0. Use the context of all such w_c with T_c at most the current index, in increasing order. This moves its introduction one index earlier. Since c < T_c < J_c, the action L for c has already been defined and contains no w_c. Leave the action at J_c constant with value w_c.

Let P̂ denote the arithmetic interpretation of the point pairing. On input P̂(x,v), let the action of T_c be the v-fold iterate of L on x as before. On every input outside the range of P̂ let it return w_c. This uses the same primitive recursive range test and one parameter projection. The action at T_0=0 stays the original decoder. Every P̂ value is positive, so the point named by I(0,T_c) now has value w_c. No iteration equation is changed. Rows 6 and 10 call the iterator only on pairs. Other rows use ordinary equality, the decoder and the unchanged map constructors.

The same quantifier-free induction gives a w_c with L(w_c)=L(0) and either L(Sw_c) distinct from L(0) or L constant. In the first case the discriminator in row 1 returns L(0). In the second case it returns L(b)=L(0). Thus the same w_c works for every b. As in Ordinary.tex, discharge the existential choices in decreasing T_c order. The index inequality above supplies the eigenvariable condition. The added off-range projection has fixed template cost and preserves the elementary proof construction. The alarm still reads as zero equal to the positive P̂(0,0).

**From a U-refutation to a numerical alarm.** The positive-source, congruence and alias constructions in §5 use unchanged rows. The gate for a represented map f with positive label c is now

    D(f(0), f(S h_f), f(v)) = f(h_f),    h_f = I(0,I(c,0)).

The two uses at different v have exactly the same h_f. The equalizer, binary choices, finite diagrams and witness argument use this common name only through the displayed equation. They never demand any other property of J_c. Substituting this fixed term therefore gives the same derivations. Its constructor cost is smaller. The consistency comparison in §6 and the set-theory arguments in §8 concern the same U and T.

## Controller and launch

The construction uses [R. Gutin's Z₂ 154 search and NF130 template](https://github.com/wlad-svennik/notes/tree/main/z2-bb154/proof). The header grouping is (Z((C*)+)). The cost is 93 retained states plus 69 decoder states. Repacking the full program is essential. The machine is not a single edit to the original transition table.

The finite parameters replacing those in the LT164 controller companion and transfer/ControllerTransfer.tex are as follows.

| Quantity | LT162 |
|---|---:|
| Blank-tape steps to cut | 432,506 |
| State, head relative to start, address | 127, −10, 342 |
| Padding | 444 |
| O, T, R, B, C, L, S | 0, 0, 9, 0, 31, 0, 49 |
| Entry and first W test in sites.tsv | 2855, 2887 |
| Increments and tests | 1,543 and 1,361 |
| Sites and distinct addresses | 2,904 and 2,621 |
| Routing cases and maximum window moves | 4,266 and 333 |
| Extra failed tests of L, C, O | 43, 2, 3 |
| Cached routing cases and positivity tuples | 3,982 and 197,520 |

At the cut the partial header gives E(0,31)=993. The ten blocks use ranks 9 down to 0, b=0 and c=32 through 41. The 110 outputs have minimum 28, also the minimum among the first 108, with maximum bit length 1,385. The last row contains C and the exceptional final instance is discarded. The first W test debits the packed stack by one. In the stack pairing Q(x,y)=(x+y)(x+y+1)/2+y, the identity Q(x,y)−1=Q(x+1,y−1) for y>0 raises the retained entries and header by one. The tail becomes 48=Q(6,Q(2,0)). The 110 observations therefore see the shifted retained entries, 994 and 6. The reset hides 2 before observation. This restores the same regular epoch with W=2, bottom 3 and T=C=B=0.

The counter file uses the same local identities. In the width and step estimates of ControllerTransfer.tex replace 443 by 444 and 431118 by 432506. The width is still bounded by Z³, the span is still 333, and 217 is within the 231-letter bound. The original elementary estimates have ample slack for these constants. Consequently the following epoch simulation and proof enumeration argument apply with the new word. In the padding argument of LT164 §2 use 162 as the base size.

## Search provenance

The original search used starting trees init104, random seed 104 and mode 2, with 24 initial attempts per seed. It searched permutations while keeping the last row fixed. The first success with 69 decoder states occurred between rounds 1400 and 1500, and retained the original order. The file 104.log records the run. The selected parse is saved as winner.tree. The included program increases the number of attempts on that single tree to reproduce the chosen wiring quickly. From the search directory run

    g++ -O3 -std=c++20 -march=native -DWORD_LIMIT=286 search.cpp -o search
    ./search winner.tree 104 0 1 < short > layouts
    grep -Fx -f ../selected.layout layouts

The exact search trajectory can vary by compiler. No C++ search is needed to check the table. The verifier takes selected.layout as the witness.
