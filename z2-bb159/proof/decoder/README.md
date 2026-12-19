# The 66-state decoder

Ten rules give 178 postfix symbols. Their program tree and the short header use 65 physical states. State 158 carries out a separate comparison. Together with 93 retained states from the NF130 register machine, this gives **159 working states**.

## Reproduce the machine

Run `python3 -B replay.py` from this directory with Python 3.9 or later and assertions enabled. It takes no search step and leaves the saved files untouched. The [rule renderer](rules.py) builds the ten rows in order. The [assembler](assemble.py) and [replay script](replay.py) combine the [saved layout](selected.layout), [row options](options.txt) and [template](template130.tm). They check the [word](../source/word.txt) and [table](../source/machine.tm) byte for byte.

Each table row gives current state, read bit, write bit, direction and next state. Start in state 0 on an all-zero two-way infinite tape. State 159 means halt. The only transition into it is `44 0 0 L 159`.

The [finite tests](check.py) check graph accessibility and run 431,118 steps from the blank tape. The checkpoint has state 127, head position −10, control address 598, registers 0, 0, 9, 0, 30, 0, 49 and padding length 443. The controller check follows every enabled return branch for 2,371 nonterminal instructions, covering 3,480 controller phases and 3,520 gate visits. It admits extra decrements only on slots known to be empty. The script also checks thirteen local traces, 768 ordinary register cases, 600 installation cases and an invalid borrow example. These finite checks are separate from the Lean proof of the simulation for unbounded register values.

## How two forks share one state

The program tree is entered from a 0, the header `((Z(C*))+)` from a 1. Left and right branches receive bits 1 and 0 respectively. State 109 implements both `(C(*+))` and `(C*)`. The former is always entered from a 1 and the latter from a 0.

* On a 1 both need `C`, so state 109 goes left to state 61.
* On a 0 state 109 moves right to 142 to inspect the caller. A previous 1 sends the head back left to 136. The original 0 then sends it left to 80 for `(*+)`. A previous 0 sends the head back left to 141. The original 0 then sends it left to 62 for `*`.

Each route preserves the tape. The detour uses states already present in the decoder.

The reset operation also reuses a fork. State 61 on a 1 moves right to 71, the fork `((Z+)*)`. A 0 takes it left to 62 for `*`. Two successive 1s pass through 70, 130 and 81 to reach 60 for `Z`. The comparison uses its own state. State 40 on a 0 goes left to 158, which dispatches to 120 on a 0 and 69 on a 1.

## Restricted optimality

Run `python3 -B layout_trace.py selected -v` for a trace of each shared fork. Local index 41 denotes physical state 109. The program and header have 180 fork occurrences and 79 distinct forks. Fourteen pairs of different forks share states, leaving 65 physical states.

A fork entered from a 1 and another entered from a 0 may share when, on each bit, either their children agree or a relay can recover the required children. Specifically, on bit $b$ the relay has children $a,c$ whose $b$-children are the two desired targets, in that order. The relay cannot send the head immediately back to the same corresponding fork. For this test the child of `C` on 1 is `Z`.

The [matching calculation](split_bound.py) allows each of five forks with both incoming bits to have a separate state for each bit. This gives 42 slots on each side. The calculation checks a matching and a vertex cover of size 19, including five pairs reuniting those split forks in the matching. The [Lean certificate](../packing/README.md) establishes the minimum for these sharing rules and this comparison method on the two fixed trees. The comparison requires one extra state because no fork has `*` as its left child's left child and `(B*)` as its right child's left child.
