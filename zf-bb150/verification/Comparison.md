# Search for a 149-state machine

The extra comparison state in this table is 149. The tested layout sends 40 on zero straight to 120, puts the B selector in 120 on one, and puts the star selector in 112 on one. State 112 on zero enters 126. The four runs try its two directions and two writes. Five entries are synthesized together, both branches of 113 and 126 and the read-one branch of 49.

The arithmetic target is the comparison routine after B and star. With input registers B, C, T the returned T should be B when C equals T + 1, and zero otherwise. The exit must restore the address used by the final C test and clear B and the scratch registers. The finite test also admits a retry through the rank dispatcher when a zero output is required and the remaining C count is positive and no bigger than its initial value. That final C test removes another unit. A retry has B zero, so a correct routine would eventually produce zero.

The search assigns a transition only when first reached. It checks small numerical examples, including the cube of all B, C, T from 0 to 3, with earlier rejection on failed examples. It treats the scanner as a binary increment and skips unary selector loops. It restricts the address prefix, transition destinations and register operations, and limits each control path and whole run. Any surviving assignment would still need its startup, actual scanner, all possible inputs and comparison semantics proved separately.

| Argument | Write and move | Branches at depth five | Survivors |
|---|---|---:|---:|
| 0 | 0 L | 212,276,064 | 0 |
| 1 | 1 L | 9,898,764 | 0 |
| 2 | 0 R | 4,138,632 | 0 |
| 3 | 1 R | 3,002,172 | 0 |

There were 229,315,632 visits at depth five. They count search branches, including attempts discarded mid-test. This is a heuristic negative result. It gives no lower bound for a decoder or a machine.

Run next to the unmodified 150-state machine file on an x86 processor supporting POPCNT.

```sh
g++ -O3 -mpopcnt comparison.cpp -o comparison
for i in 0 1 2 3
do
  ./comparison "$i"
done
```

The final line of standard error gives depth counts starting at zero, then the survivor count. Intermediate scores count examples passed by a current branch.
