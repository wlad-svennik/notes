# Sharp thresholds and resilience for random partial Boolean matrices

**R. Gutin · Research draft for comment · 30 December 2026 · Not peer reviewed**

[Read the paper (PDF)](PartialBooleanMatrices.pdf) · [LaTeX source](PartialBooleanMatrices.tex)

Suppose some entries of a square Boolean matrix are fixed, and the rest can be chosen freely. One rectangle per row always suffices to cover the required ones while avoiding all fixed zeros. When must *every* optimal cover use this construction, up to swapping rows and columns? How many fixed entries must be erased before another cover becomes possible?

## Results

Independently prescribe each entry to be zero with probability $q$, one with probability $\pi$, and otherwise leave it free. Let $T$ be the least Boolean rank of a completion. Write $\ell=\ln(n\pi)$ and $A=(\ln 2)^2$. Assume $\ell/\ln\ln n\to\infty$.

- **Above the threshold** ($q\ell\to\gamma>A$), with high probability $T=n$ and every minimum cover uses either one star per row or one star per column. There can be many choices for the free entries. The erasure costs of breaking this rigidity and reducing the rank both have exponent $1-A/\gamma$ in $n\pi$.
- **At the particular choice** $q=A/\ell$, the ratio $T/n$ tends to one in probability, yet with high probability a cover saves at least a constant times $n/\ell$ rectangles. Corollary 1.3 gives the complementary upper bound on the saving.
- **The finer transition is open.** Theorem 1.2 puts it between $F=c\ln n$ and $F=(\ln n)^{16}$, where $F=n\pi\exp(-A/q)$ and $c$ is a small positive absolute constant.

Section 1.1 compares the conclusions with [Zhang's preprint](https://doi.org/10.5281/zenodo.24781504) and the [earlier research archive](https://github.com/VonEquinox/Math/tree/75d8b5687eed44c1148b98677de04fe5ddc1c539/research/open-problems-2026-11/nmf_completion/proofs). The main arguments are in Proposition 2.4 (disjoint local obstructions) and Lemma 3.2 and Proposition 3.3 (overlapping affine grids).

## Build

Run the following commands with a standard TeX Live installation. The bibliography is in the source.

    pdflatex -interaction=nonstopmode -halt-on-error PartialBooleanMatrices.tex
    pdflatex -interaction=nonstopmode -halt-on-error PartialBooleanMatrices.tex

OpenAI's ChatGPT (Codex) assisted extensively with the mathematics, literature search, checks and writing. The paper describes its use. Corrections and references are welcome.
