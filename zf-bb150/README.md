# ZF Fusion 150

R. Gutin · Updated 21 December 2026

[Transition table](ZF_Fusion_150.tm) · [Lean theorem](proof/source/Verified150.lean) · [Proof guide](proof/) · [Lean archive](ZF_Fusion_150_Lean.zip) · [Written proof](ZF_Fusion_150.pdf)

The binary machine has **150 working states**. Lean proves that the published table halts on a blank tape if and only if ZF has a finite refutation. All 147 modules passed [kernel replay](proof/verification.log) with Lean 4.35.0.

The [graph construction](proof/source/FromMachine.lean) turns nonhalting into a model of ZF, including both first-order schemas. Thus a ZF refutation implies halting. For the reverse implication Lean [constructs a point model](proof/source/Realization150.lean) in its own universe hierarchy, ruling out halting outright. The separate argument from consistency of ZF via a model of $V=L$ in the written proof remains informal. See the [scope of the formal result](proof/#strength-of-the-result).

## What changed

For a map named by $c$, the action of $H(c)=c\,0$ chooses a preimage on the range of $c$. The resulting equation is

$$c(H(c)(cb))=cb.$$

The witness row shrinks from 26 to 13 postfix symbols. The collection row applies two maps to a shared argument and shrinks from 55 to 42 symbols. The prefix row gains one symbol. The other six rows are unchanged.

| Quantity | Fusion 157 | Fusion 150 |
| --- | ---: | ---: |
| Postfix symbols | 183 | 158 |
| Arithmetic instructions | 2,477 | 2,207 |
| Fixed states | 93 | 93 |
| Decoder and comparison states | 64 | 57 |
| **Working states** | **157** | **150** |

## Run the checks

For the formal proof, use Lean 4.35.0 and Python 3.10 or later. From this directory run

```sh
cmp ZF_Fusion_150.tm proof/source/machine.tm
cmp verification/word.txt proof/source/word.txt
cd proof
sha256sum -c SHA256SUMS
NJ=4 python3 build.py
python3 negative.py
```

The [20 December archive](ZF_Fusion_150_Verification.zip), its [LaTeX source](verification/ZF_Fusion_150.tex) and the PDF predate the Lean proof. Their verification status describes that release. To reproduce those independent finite checks, start again in this directory and run

```sh
sh verification/check.sh
cmp ZF_Fusion_150.tm verification/machine.tm
```

The [verification directory](verification/) contains the same files as the archive, including both checkers, the [nine rows](verification/word.txt), the [expected output](verification/checks.log), and the [decoder search](verification/search/). The checks need Python 3.10 or later, a POSIX shell and `sha256sum`.

## Read the table

Start in state 0 on an all-zero, two-way infinite tape. Each of the 300 lines gives the state, bit read, bit written, direction and destination. The only transition into halt state 150 is `44 0 0 L 150`.

SHA-256 of `ZF_Fusion_150.tm`

```text
3da3db7f7fcf4cd0f223ec5fcd0decc2d3c1fa6d22adec6f4f072a1d31607714
```
