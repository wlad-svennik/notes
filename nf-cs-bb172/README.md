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

**The two 166-state proof recognizers.** [Download the complete Lean project](NF_CS_166_Proof.zip) or [read the endpoint declarations](ProofInput166.lean). On every proof number n and every fuel budget k, both literal machines halt exactly when their source interpreters detect contradiction within k+1 commands. With the release's diagonal input F(n), Lean proves that some input halts exactly when the corresponding ground calculus derives code 3. The project contains the 798 Lean modules in those proofs and rebuilds using the Lean 4.35.0 standard distribution. Each final theorem uses propext, Classical.choice and Quot.sound. The first-order identification of the ground calculi with full NF+CS is being checked separately.

**Blank and one-mark initialization.** The [machine verification project](NF_CS_Machine_Lean.zip) checks the blank and marked boot configurations after 10,244 and 66,183 steps. From blank the machine reaches the first fresh census frame after 213,191 steps. The archive includes the complete written proofs and executable verifiers for the autonomous machines. Their end-to-end Lean calibration remains in progress.

The machine construction and state reductions are due to R. Gutin. The companion work on choice and consistency strength is by R. Gutin and E. Glazer.
