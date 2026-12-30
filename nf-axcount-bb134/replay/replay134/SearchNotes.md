# How the search saved a state

The 135-state machine had 92 shared states, 42 ordinary decoder states and a dedicated comparison state. The new decoder handles comparison through an existing state. This reduces the total to 134 while the word grows from 127 to 130 letters.

| Quantity | Predecessor | New machine |
| --- | ---: | ---: |
| Working states | 135 | 134 |
| Decoder including comparison | 43 | 42 |
| Postfix letters | 127 | 130 |
| Register instructions | 1,820 | 1,883 |
| Controller phases | 2,676 | 2,769 |

## The useful substitution

The old word ordered its rows L, F, U, K, D, G, X. The winner orders them L, G, U, K, D, F, X. Only G changes its formula.

```text
Z+Z+*B*A*C*BZC*+*AC***
Z+Z*BC**A*C*BC*ZC*+*AC***
```

Write application by juxtaposition, associate to the left, let \(F\) denote the interpretation of 1 and \(J\) that of 0, and write \(Hc = E(0,c)\). The first line names the generator by \(FF\). The second names it by \(FJ\) and replaces the free first argument \(b\) with \(bc\). Its equation is

\[
  (FJ)\,(bc)\,a\,c = (bc)\,(Hc)\,(ac).
\]

For a desired argument \(d\), take \(b=Kd\). Since \((Kd)c\) is equivalent to \(d\), the congruence rules recover the unrestricted equation. The underlying algebra supplies both names for the generator. The counting argument starts its cancellation chain at \(J\). The full proof also checks the positivity conditions, row order, cache and startup.

The substitution adds two occurrences of `BC*` to the generator. Repeated substrings can share branches of the decoder. The winning binary parse has 50 distinct internal forks including the header. Pairing compatible forks and routing their callers gives 42 states, including reset and comparison. The number of letters alone would have ranked this candidate below the predecessor.

## Reproducing the search

The seed file [seeds.json](seeds.json) records the initial layout, search parameters and the chosen rows. [variants.py](variants.py) recreates [ax-s.v](ax-s.v) byte for byte. Its seven families are L, F, U, K, D, G and X in that order. Each line starts with a count followed by pairs of a postfix word and a final-position flag. The variants are search hypotheses. Only the published result carries a proof.

The winning family and variant indices are zero-based. They are `0.0, 5.22, 2.0, 3.0, 4.0, 1.0, 6.0`. The C++ driver starts at the initial tree, mutates row choices and order, and searches binary parses by simulated annealing. It rewards opportunities to share the reset and comparison paths. It keeps a pool of layouts and checks concrete decoder paths before reporting candidates. Evaluation counts include repeats.

The original command used the following arguments.

```sh
./axs axcount 43 572932 38000000 .47
```

The arguments select the theory, decoder ceiling, random seed, evaluation budget and CPU throttle. The replay uses the same seed with a 26,200,000-evaluation budget and no sleeping. On the reference run the first winning layout was output line 90, between the progress reports at 25,682,262 and 26,186,123 evaluations. The reference compiler was GNU g++ 14.2.0 with `-O3 -std=c++20 -march=native` on an AMD EPYC 9V74.

[winning.layout](winning.layout) contains a comma-separated row tag, a parenthesized binary tree, the decoder cost, four entry labels and the two outgoing edges of each decoder state. The entry labels select the word, header, reset and comparison. A negative comparison label calls for an extra state. A negative edge uses a rightward lookup. Values 0 through 5 denote A, B, C, Z, star and plus.

## Independent checks

[assemble.py](assemble.py) uses the original 136-state table as a source of transitions and applies the shared controller changes. It also reconstructs the 135-state predecessor in its published state numbering. [verify.py](verify.py) compiles the word into a register program and checks every enabled controller return in a 50-cell window. It checks graph accessibility, the unique halt transition and the exact blank-tape startup at step 385,830. Register tests cover 768 ordinary cases, 600 installations and a failed borrow.

[projection.py](projection.py) provides a quick necessary test for proof words. It distinguishes zero, one, odd numbers above one and two classes of positive even codes. To split the even codes, follow the right operand of each application until reaching zero or an odd code. Instantiate each row over the finite classes and close the resulting Horn clauses under detachment.

```sh
python3 projection.py winning.layout
```

The detector requires the abstract pair (0,1). Its presence leaves the test inconclusive. Its absence rules out the intended derivation from the rows and zero. For example, omitting the header prevents promotion of atomic rows, and the remaining rules preserve the parity of the rightmost leaf. This explains why simply deleting the header did not yield a further reduction. The projection omits boot and arithmetic. The finite checks and search do not establish minimality or decide whether the machine halts.
