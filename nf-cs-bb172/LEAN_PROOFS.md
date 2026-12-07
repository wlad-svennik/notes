# Kernel checks for the reduced NF+CS machines

Use Lean 4.35.0 and Lake from the same toolchain. This project needs only Lean and Std. Run these commands in this directory of the extracted release, keeping the sibling machines directory in place.

```sh
lake build
lake env leanchecker NFCSMachineChecks
```

## Literal machines and unrestricted inputs

| Modules | Formal conclusion |
| --- | --- |
| LiteralTableFiles, BinaryTM, GeneratedTables | Reading each of the five numbered public transition files yields the exact instruction function used by its proofs. State and bit order, symbols, directions and targets are checked during parsing. Tape configurations use unbounded natural numbers for the two finite-support tape halves. |
| TableFacts | Both inputs of each working state are present, all targets are in range, and every working state is accessible in the control graph for the 172, 171 and both 166 tables. |
| BootFrames, Blank172Fresh | From blank, 10,244 literal steps reach the PC28 register frame, and 213,191 reach the specified fresh census frame. From the single mark at −1, 66,183 steps reach the PC0 frame. |
| TallyArithmetic, TallyMachine | For arbitrary rank and preserved registers, the right-hand enumeration counter supplies that rank to STREAM, stores its successor and reaches PC8. |
| RegisterEngine, EngineInstances | The literal machines implement increment and both decrement outcomes on each of their eight selected registers. The induction allows arbitrarily large values and untouched suffix registers. |
| ComparatorMachine, ObserverMachine, AutonomousObserver, BlankComparator, MarkedComparator | The comparator and the observer perform their stated operations on arbitrary register values satisfying their entry conditions. On the two 166-state tables, the observer halts for cache 3 and returns without halting along its return path for every other value. |
| InputFrame, PhysicalFieldReader, BoundReader | For every pair of natural numbers a,b and every fuel supply k, the actual ten- and nine-row 166-state tables take the physical tape encoding the Cantor pair P(a,b) to PC17 with LEFT=a, OUT=0 and STREAM=b. The other registers and the suffix have their specified values. |
| CommandReturn | One completed command consumes one six-cell return block, adds six padding cells and preserves the numerical payload. On exhaustion the machine scans a blank ray forever. |
| Intermediate167, Ten166Run, Nine166Run | With proof number zero the 167-state intermediate returns to its complete initial configuration after 1,946 steps. On zero with zero return blocks, both 166-state machines eventually scan forever. |
| NFCSShapeWords, NFCSEmitter, NFCSBatchPlan | The literal instruction shapes determine the stock ten-row and countdown nine-row emitter words. The emitted rows have the asserted values on an arbitrary protected stack. |
| NFCSNumericalCompleteness, NFCSConcreteQuotient, NFCSUpperRows, NFCSRowBounds | The numerical calculus supplies a quotient model and the guarded Cantorian row law. The upper construction proves row soundness in its chart, including the exceptional cases. |

The 8,686 unbroken controller paths use a separate generated proof suite. See the controller directory. The logical identification with first-order NF plus full Cantorian Sets uses the larger project in calibration/. The existence of the modules listed here does not by itself give an end-to-end halting theorem for the reduced machines.

The register-engine construction is associated with the ZF engine distribution. Its license is included as LICENSE.ZF_ENGINE.txt. The DominatedImplication library carries the included MIT No Attribution license.
