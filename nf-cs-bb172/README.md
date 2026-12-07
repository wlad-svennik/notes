# NF plus full Cantorian Sets

**The 172-state binary Turing machine, started on an entirely blank tape, halts if and only if first-order NF plus full Cantorian Sets proves a contradiction.** Full Cantorian Sets asserts that every Cantorian set is strongly Cantorian. Lean also proves that this machine runs forever exactly when ZFC together with the finite Mahlo scheme is consistent. The scheme asserts, separately for each external natural number n, that an n-Mahlo cardinal exists. The tape is infinite in both directions. Each state count includes the working states and excludes the separate halt label.

| Working states | Initial tape | What Lean proves |
| ---: | --- | --- |
| [172](NF_CS_172_blank.tm) | Entirely blank | Halts iff NF+CS derives falsum |
| [171](NF_CS_171_one_mark.tm) | One mark at cell −1, head at 0 | Halts iff NF+CS derives falsum |
| [171](NF_CS_171_on_head.tm) | One mark directly under the head | Halts iff NF+CS derives falsum |
| [171](NF_CS_171_three_marks.tm) | Marks at −3, −2 and −1, head at 0, stock ten-row program | Halts iff NF+CS derives falsum |
| 167, [ten rows](NF_CS_167_fixed_header.tm) or [nine rows](NF_CS_167_nine_rows.tm) | Supplied number in a unary register, with the same right-hand tape contents for every input | For each table, some input halts iff NF+CS derives falsum |
| 166, [ten rows](NF_CS_166_ten_rows.tm) or [nine rows](NF_CS_166_nine_rows.tm) | Supplied number and finitely many six-cell return blocks | For each table and each of the two published block budgets, some input halts iff NF+CS derives falsum |

**[Read the twelve Lean theorem statements](NFCSRelease.lean)** or **[download the full source project](NF_CS_Full_Lean.zip)**. Each public statement reads the literal five-column transition file. The proof connects its binary steps to the register program, the proof calculus and derivability of falsum in first-order NF+CS. The [axiom report](RELEASE_AXIOMS.txt) lists precisely propositional extensionality, classical choice and quotient soundness for all twelve statements.

Run this command in the extracted NF_CS_Full_Lean directory with Lean 4.35.0 and Python 3.

```sh
bash verify.sh NFCSRelease 2
```

[GitHub Actions verification](https://github.com/wlad-svennik/notes/actions/workflows/nfcs-lean.yml) · [Theorem guide](LEAN_PROOFS.md) · [Companion set-theory results](SET_THEORY.md) · [Blank tape and the Mahlo scheme](NFCSMahlo.lean)

The 166-state pointwise theorem identifies exactly which commands the machine can inspect for every proof number and block budget. The compact budget first increases at 5, 230 and 359,026,205. Its required block count grows at most doubly logarithmically in the supplied number. [Standalone numerical proof](NF_CS_166_Proof.zip)

The [original construction and verification archive](NF_CS_Three_Hour_Extension.zip) includes the other startup conventions, alternative row presentations, and failed reduction attempts. All 418 recorded hashes and 29 executable verification steps passed in the [construction replay](replay.txt). The state counts above are upper bounds. The earlier [204-state blank machine](Historical204.lean) has a separate axiom inventory.

A new Lean [counterexample for the 171-state blank search](RankForkCounterexample.lean) rules out all 688 choices of the remaining selector instruction in one candidate family. Eighteen choices pass the entire blank startup and all 4,387 fixed transfers. Each still fails the required empty-tally return after 421 steps. [Download the counterexample and replay](NF_CS_171_Frontier.zip)

The machine construction is due to R. Gutin. The full-CS interpretation draws on the companion mathematical work of R. Gutin and E. Glazer.
