# NF plus full Cantorian Sets

R. Gutin's latest construction has **172 working states from a blank tape**, **171 from one fixed mark at cell −1**, and **166 on a supplied finite proof input**. All machines use two symbols on a two-way infinite tape. The head starts at cell 0. The halt label is separate from the working states.

| Working states | Initial tape | Construction |
| ---: | --- | --- |
| 172 | All cells zero | Autonomous proof enumeration |
| 171 | Only cell −1 set | Autonomous proof enumeration |
| 167 | Supplied proof number and a fixed right exterior | Ten-row checker |
| 166 | Supplied proof number and a finite supply of command-return blocks | Ten-row checker |
| 166 | Same input convention | Nine-row checker with a different instruction table |

For the autonomous machines the claimed calibration is that the machine halts exactly when first-order NF plus full Cantorian Sets proves a contradiction. For a supplied-input checker the claim quantifies over the proof input: the theory proves a contradiction exactly when **some** encoded input makes the checker halt. These are upper bounds. Full Cantorian Sets asserts that every Cantorian set is strongly Cantorian.

## Reproducible evidence

The original machine release includes the literal transition files, initial-tape definitions, source programs, transfer arguments and executable verifiers. After unpacking it, run the following from its NF_CS_Extension directory with Python 3 and a C++17 compiler.

```sh
python3 -B verify_all.py --parent --scanners
```

A fresh replay passed 418 file-hash checks and all 29 verification steps. These include the two distinct 166-state tables and several failed reductions, which are preserved as counterexamples.

The accompanying Lean verification establishes the literal blank and one-mark startup configurations after 10,244 and 66,183 steps, respectively. It also proves unbounded register operations and the equality comparator on both 166-state tables. The full-calibration theorem for the 172-state blank machine and the existential halting theorem for the 166-state checkers still require a compositional proof from the physical controller through the source program to first-order refutation. A successful replay or a finite trace alone does not establish either equivalence.

The machine construction and state reductions are due to R. Gutin. The companion work on choice and consistency strength is by R. Gutin and E. Glazer.
