# NF, NF+AxCount and NF+CS machines

R. Gutin · 2 December 2026

## Verified machines

Each binary Turing machine uses a two-way infinite tape and starts with its head at cell 0. A blank tape contains only zeros. For a prepared tape, place ones at the listed cells and zeros everywhere else. The initialization column counts transitions to the verified source configuration.

| Theory | Tape | Working states and table | Start state | Initialization |
| --- | --- | ---: | ---: | ---: |
| NF | Blank | [159](fast-starts/NF_159.tm) | 0 | 9,154 |
| NF + full Rosser Axiom of Counting | Blank | [170](fast-starts/NF_AxCount_170.tm) | 0 | 6,554 |
| NF + full Cantorian Sets | Blank | [181](fast-starts/NF_CS_181.tm) | 0 | 10,981 |
| NF | One at +6 | [158](prepared/NF_158_One_Mark_6.tm) | 0 | 10,128 |
| NF + full Rosser Axiom of Counting | One at +1 | [169](prepared/NF_AxCount_169_One_Mark.tm) | 78 | 6,553 |
| NF + full Rosser Axiom of Counting | Ones at +1 and +2 | [169](prepared/NF_AxCount_169_Two_Marks.tm) | 55 | 6,552 |
| NF + full Cantorian Sets | One at −1 | [180](fast-starts/NF_CS_180.tm) | 0 | 10,980 |

Each table lists current state, symbol read, symbol written, head direction and next state. State $n$ halts in a table with $n$ working states.

## Verification packets

Extract each ZIP and run `python3 verify.py` in the machine's directory. The NF+CS packet also includes `python3 verify_prepared.py` for the 180-state table.

| Machine | Packet |
| --- | --- |
| NF 159, blank | [9,154-step startup](NF_159_Faster_Start_2026-12-02.zip) |
| NF 158, one mark | [Mark at +6](NF_158_Mark_Plus_6_2026-12-02.zip) |
| NF+AxCount 169, one mark | [Mark at +1, 6,553-step startup](NF_AxCount_169_One_Mark_6553.zip) |
| NF+AxCount 170, blank, and 169, two marks | [6,554-step and 6,552-step startups](NF_AxCount_170_169_Starts_6554.zip) |
| NF+AxCount, 1,396-instruction source | [Compact program, proof and checker](NF_AxCount_1396_Source_2026-12-02.zip) |
| NF+AxCount, direct binary compilations | [2,567 instructions in 172 states and 1,841 instructions in 206 states](NF_AxCount_Direct_Compilations_2026-12-02.zip) |
| NF+AxCount, 1,841-instruction source | [Short program, proof and compiler expansion](NF_AxCount_1841_Source_2026-12-02.zip) |
| NF+AxCount, 2,576-instruction source | [Source, equivalence proof and direct 172-state table](NF_AxCount_2576_Source_2026-12-02.zip) |
| NF+CS 181 and 180 | [3,318-instruction source and both tables](NF_CS_181_Shorter_Program_2026-12-02.zip) |

The 1,396-instruction NF+AxCount program saves 1,213 of the original 2,609 instructions. After the arithmetic simplifications below, it removes three transfers whose source is already zero, 219 transfers into empty registers and one jump. For the 219 transfers, the program leaves the value in place and exchanges the register names used by later instructions. The verifier checks these choices across every branch. A second checker compares the expanded source byte for byte with the source used by all three fast-start tables and replays their machine certificates. Both checkers are in the [1,396-instruction packet](NF_AxCount_1396_Source_2026-12-02.zip).

The final source step removes an explicit jump back to the root. The source semantics already wrap the zero exit of the last loop back to instruction 0. The packet includes the 1,397-site explicit-jump program in `stages/27.json`. The native decoder generator passes every site check on that version. On the 1,396-site spelling its raw output fails the final zero-return check. The verified 170- and 169-state binaries use the reference expansion, which restores the explicit jump.

The 1,841-instruction NF+AxCount program removes 768 instructions. It eliminates 35 unnecessary stack pushes followed by pops, and replaces one 35-instruction construction of the numeral three with two increments of TOP. The verifier checks the nine register values and control flow at all 36 replacements. Expanding these blocks reconstructs the source of the [6,620-step, 170-state blank machine](NF_AxCount_170_Blank_6620.zip). The 2,576-instruction intermediate program also has a separately verified direct 172-state compilation.

Earlier constructions include the [original blank-tape tables](NF_Machines_159_170_181_2026-12-02.zip), the [original prepared-tape tables](NF_Prepared_Tape_Checkpoints_2026-12-02.zip), and [NF 158 with a mark at +7](NF_158_One_Mark_2026-12-02.zip). The [NF+AxCount faster-start packet](NF_AxCount_Faster_Starts_2026-12-02.zip) also preserves the 7,816-step three-mark alternative.

Run `sha256sum -c SHA256SUMS` in this directory to verify all published tables and packets against the [checksums](SHA256SUMS).

The verifiers check initialization and the connection to each inherited
proof-search program. Under the logical calibration supplied for each theory,
its machine halts exactly when the theory is inconsistent. The state counts
give upper bounds.

The results PDF, *Choice and Consistency Strength in NF and NFU*, is by
R. Gutin and E. Glazer.
