# Sharp thresholds and resilience for random partial Boolean matrices

**R. Gutin · Research draft 3 for comment · 30 December 2026 · Not peer reviewed**

[Read the paper (PDF)](PartialBooleanMatrices.pdf) · [LaTeX source](PartialBooleanMatrices.tex)

One rectangle per row always suffices to cover the prescribed ones of a partial Boolean matrix while avoiding its zeros. When does every minimum cover have to use one star per row or one star per column? At the critical probability, how many rectangles can we save?

Independently prescribe each entry of an $n\times n$ matrix to be zero with probability $q$, one with probability $\pi$, and otherwise leave it free. Let $T$ be the minimum Boolean rank of a completion. Write $L=\ln n$, $\ell=\ln(n\pi)$ and $A=(\ln 2)^2$.

## The sharp critical deficit

**Theorem 1.3** replaces the order bounds in [draft 2](https://github.com/wlad-svennik/notes/tree/62c36e37b85d8b490cc27a94c9ace0c7c6278f85/partial-boolean-matrices). If $\ell/\ln L\to\infty$ and $q=A/\ell$, then for an absolute constant $C$, with high probability

$$
\left|\frac{\ell(n-T)}{n}-\ln(L\ell)\right|\le C.
$$

For fixed $\pi\in(0,1)$ this gives $n-T\sim 2n\ln\ln n/\ln n$ in probability. In general the leading coefficient on the scale $n\ln L/\ell$ depends on the number of prescribed ones.

| Expected ones per row $n\pi$ | Limit in probability of $\ell(n-T)/(n\ln L)$ |
| --- | --- |
| $n^\theta$ for fixed $0<\theta<1$ | $2$ |
| $\exp(L^\theta)$ for fixed $0<\theta<1$ | $1+\theta$ |
| $\exp((\ln L)^2)$ | $1$ |

Section 5 searches over partitions of blocks of rows. A weighted second moment bounds the effect of overlap between two candidate designs. Sections 6–8 prove the converse by estimating the cost of repeated neighbours and controlling the probability that many prescribed ones are missed together. The limiting behaviour of the bounded additive correction remains open.

## Exact rank and resilience

- **Theorem 1.1.** Assume $\ell/\ln L\to\infty$. If $q\ell\to\gamma>A$, then with high probability $T=n$ and every minimum cover consists of row stars or of column stars. The erasure costs of breaking this rigidity and reducing the rank both have exponent $1-A/\gamma$ in $n\pi$.
- **Theorem 1.2.** Write $F=n\pi\exp(-A/q)$, taking $F=0$ at $q=0$. For a small absolute $c>0$, $F\le cL$ gives $T<n$ with high probability. For $F\ge L^{16}$, exact rank and rigidity hold with high probability. Locating the transition more precisely remains open.

## Earlier work

Section 1.1 credits [Yuao Zhang](https://doi.org/10.5281/zenodo.24781504) for the colouring and blocking arguments and the [VonEquinox/Math archive](https://github.com/VonEquinox/Math/tree/75d8b5687eed44c1148b98677de04fe5ddc1c539/research/open-problems-2026-11/nmf_completion/proofs) for the earlier rank, rigidity and resilience bounds, removal of stars and sparse truncation. It also explains the connection with edge-identifying cover-free families. The paper cites the earlier radio-network, group-testing and probabilistic arguments where they enter the proof.

## Build

Run both commands with a standard TeX Live installation. The bibliography is in the source.

    pdflatex -interaction=nonstopmode -halt-on-error PartialBooleanMatrices.tex
    pdflatex -interaction=nonstopmode -halt-on-error PartialBooleanMatrices.tex

OpenAI's ChatGPT (Codex) assisted extensively with the mathematics, literature search, checks and writing. The paper describes its use. Corrections and references are welcome.
