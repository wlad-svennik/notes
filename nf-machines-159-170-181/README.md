# NF, NF+AxCount and NF+CS machines

R. Gutin · 2 December 2026

## Blank tape

Each binary Turing machine starts in state 0 at cell 0 of a two-way infinite
tape filled with zeros. The last column counts transitions until the machine
reaches the register configuration used in its proof of simulation.

| Theory | Working states and table | Initialization steps |
| --- | ---: | ---: |
| NF | [159](blank/NF_159.tm) | 9,298 |
| NF + full Rosser Axiom of Counting | [170](fast-starts/NF_AxCount_170.tm) | 7,955 |
| NF + full Cantorian Sets | [181](blank/NF_CS_181.tm) | 11,137 |

## Prepared tape

The head starts at cell 0. Place a 1 at each listed position and a 0 everywhere
else. The NF+AxCount table retains its designated start state 72.

| Theory | Working states and table | Start state | Cells containing 1 |
| --- | ---: | ---: | --- |
| NF | [158](prepared/NF_158.tm) | 0 | +7 |
| NF + full Rosser Axiom of Counting | [169](fast-starts/NF_AxCount_169.tm) | 72 | 0, 1, 2 |
| NF + full Cantorian Sets | [180](prepared/NF_CS_180.tm) | 0 | −1 |

Each table lists five fields per transition in the order current state,
symbol read, symbol written, head direction and next state. In a table with
$n$ working states, state $n$ halts.

## Reproduce the verification

- [Blank-tape verification packet](NF_Machines_159_170_181_2026-12-02.zip). Unzip it and run
  `python3 verify.py` in the extracted directory.
- [NF 158 one-mark verification packet](NF_158_One_Mark_2026-12-02.zip). Run
  `python3 verify.py` in the extracted directory to replay 15,136 steps from the mark at +7.
- [Earlier prepared-tape verification packet](NF_Prepared_Tape_Checkpoints_2026-12-02.zip). Unzip it, extract the
  ZIP for the theory of interest, and run `python3 verify.py` in that
  machine's directory. This packet also checks the earlier NF initialization with marks at −6 and +6.
- [NF+AxCount faster-start verification packet](NF_AxCount_Faster_Starts_2026-12-02.zip). Run
  `python3 verify.py` in the extracted directory to check both current NF+AxCount tables.
  The blank machine takes 7,955 steps and the three-mark machine takes 7,816 steps to reach
  the same verified logical configuration. The earlier packets retain the 64,169-step and
  63,702-step versions, respectively.
- [SHA-256 checksums](SHA256SUMS) cover all eight literal tables and all four packets.
  Run `sha256sum -c SHA256SUMS` in this release directory.

The verifiers check initialization and the connection to each inherited
proof-search program. Under the logical calibration supplied for each theory,
its machine halts exactly when the theory is inconsistent. The state counts
give upper bounds.

The results PDF, *Choice and Consistency Strength in NF and NFU*, is by
R. Gutin and E. Glazer.
