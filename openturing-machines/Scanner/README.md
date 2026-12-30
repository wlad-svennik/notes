# Can the seven-state return scanner lose a state?

## The exact test

Take a word x from [witness.txt](witness.txt). Put bit i of x at position i for 0 ≤ i < 50, put ones at −5 through −1 and at 52, and put zeros elsewhere. Start at position 0 in a fixed initial state. Every working transition reads a bit and moves one position left or right. On the last move it must enter a dedicated exit label at position 39, leaving the original tape intact. There is no endpoint signal.

The words occur in the intersection of the three NF controller checks. There are 135 common success-return words. The added left and right cells specify the test context. The intersection check concerns the central words only. These are obligations for a scanner that accepts the stated inputs. They need not all occur during execution from the blank tape.

## Read-only scanners

Seven working states suffice. The original subroutine uses 25, 28, 29, 30, 31, 45 and 65, with entry 25 and exit 127. The Python check verifies that these states leave every scanned bit unchanged. The [Lean replays](../TenMachines/Scanner.lean) check all 42 outcomes on the three actual tables.

Six working states fail even with unlimited access to both blank tails. The exhaustive search in [infinite.cpp](infinite.cpp) explores 604,055,588 nodes. It uses the following reductions.

1. Name states in order of first visit across the ordered tests. At an undefined row, try both directions and every known state, one fresh state if available, and the exit if the move lands on position 39. This includes all tables with fewer states by padding with unused labels.
2. Repeating a state and position on the same input forces a loop because the tape is read-only. Previously passed tests stay passed when an unused row is assigned.
3. Only positions −11 through 58 need be stored. The left blank tail starts at −6 and the right one at 53. If a successful run reached a seventh cell of either blank tail, take the final uninterrupted excursion into that tail before the first such visit. At the first hits of depths 1 through 7, two working states would coincide. The intervening segment starts and ends in the same state, sees only blanks and has net outward displacement. Repeating it farther out always stays within the blank tail. The run could never return to the goal. Entering the exit out there also fails. This justifies the finite buffer without a time cutoff.

The [positive control](positive.log) is a six-state scanner passing the first 13 tests. It fails the last one after 38 moves, exiting at position 24. The Lean file verifies all 14 endpoints for that six-state table and proves that the last endpoint differs from the target. Thus merely testing 13 of these inputs would have produced a false lead.

## Scanners with temporary writes

The second search [rapid.cpp](rapid.cpp) fixes the entry state's action on one to preserve the bit and move right in the same state. It allows up to one row changing zero to one and one row changing one to zero. Each may be executed repeatedly. It tests at most 160 moves per input, confines the head to positions −5 through 58, and demands exact tape restoration on exit. It prunes paths that cannot reach the goal in the remaining time, and states whose two rows can only move right back into that state. The same state-renaming argument applies. If exactly one row is undefined and no exit has been assigned, that row must be the exit. Repeating a full configuration, including the modified tape, forces a loop. The program distributes partial tables across workers after four rows have been assigned. Set SEARCH_THREADS to change the worker count. This is a bounded search with a stricter entry convention. The search explored 720,572,679 nodes and found no solution for all 14 tapes. Its output is in [rapid.log](rapid.log).

## Reproduction

From the project root run `bash verify.sh search`. The search executable returns 1 when it finds a candidate, 0 after exhausting all possibilities. To reproduce the positive control separately, run the following commands here.

```bash
c++ -std=c++17 -O3 infinite.cpp -o scanner-test
head -n 13 witness.txt | ./scanner-test
```

The C++ searches have no Lean completeness proof. The Lean replays certify the particular input/output comparisons. The bounds leave open different address encodings, shared states, different entry or exit contracts and more general temporary writes. They do not give a lower bound for all machines implementing any of the three theories.
