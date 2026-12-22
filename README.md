# Separation-Dependent Inverse Stability and Minimax Calibration of Bernoulli–Gaussian Dictionaries

This repository contains the code and data for the numerical studies in Section 6
and the [Lean 4 formalization](lean/README.md) of all nine named results in the paper.
The [proof map](docs/PROOF_MAP.md) links the three theorems, four lemmas and two
corollaries to their statements and hypotheses in Lean. The
[proof comparison](docs/PROOF_COMPARISON.md) explains where the arguments differ.

## Main results

The observations are independent mixtures of $m$ Bernoulli–Gaussian sources in
$\mathbb R^n$ with an unknown common activation probability and unknown Gaussian
noise covariance. The dimensions are fixed and known. The parameter class is
compact and the column gains are bounded away from zero.

**How accurately can nearly coincident responses be recovered?** Each dictionary
column $d_j$ contributes a factor $X_j=d_jd_j^\top$. The multiset of factors
represents the dictionary up to column signs and permutations. A fixed bank of
cosine means identifies this multiset and the activation probability even when
columns coincide. The uniform inverse exponent $1/m$ gives a worst-case error
upper bound of order $N^{-1/(2m)}$ on the unrestricted class.

**How much can separation save?** Write $\Delta_X(D)$ for the minimum Frobenius
distance between two factors within $D$. On classes with $\Delta_X(D)\geq\Delta$,
the minimax error and the sample size needed for a target error $\tau$ scale as

$$
r_N(\Delta)=\frac{N^{-1/2}}{\max\{\Delta,N^{-1/(2m)}\}^{m-1}},
\qquad
N_{\star,T}(\tau,\Delta)\asymp
\tau^{-2}\max\{\Delta,\tau\}^{-2(m-1)}.
$$

These minimax comparisons hold for sufficiently small $\Delta\geq0$, large $N$ and
small $\tau>0$ when the covariance class contains a positive definite matrix.
For three sources, doubling $\Delta$ above $\tau$ divides the sample-size
scale by 16. The ratio of the actual integer sample sizes is determined
only up to multiplicative constants.

**Does the procedure need to know the separation?** No. The same minimum-distance
estimator attains the full-sample minimax rate without knowing $\Delta$.
Inverting a confidence band gives uniform coverage for every $N\geq1$, even
under singular noise. At any fixed confidence level in $(1/2,1)$ the minimax
expected diameter and its sample-size requirement have the same orders as
for estimation under the positive definite covariance assumption. These results
cover factor and ray multisets and their corresponding sets.

## Paper results and Lean proofs

Lean names below omit the prefix `Calibration.`. The first two theorems share
a proof entry point. Unfold `Bank.Holds` to see the individual guarantees.

| Paper | Statement | Lean entry points |
|---|---|---|
| Theorem 2.1 | Uniform and separation-dependent inverse stability | [Concrete.upper](lean/Calibration/Concrete.lean#L211), [Bank.all_four](lean/Calibration/Bank.lean#L142) |
| Theorem 2.2 | Adaptive estimation and honest confidence regions | [Concrete.upper](lean/Calibration/Concrete.lean#L211), [Bank.Holds](lean/Calibration/Bank.lean#L63) |
| Theorem 2.3 | Sharp minimax rates for dictionary calibration | [Concrete.sharp_uniform](lean/Calibration/Concrete.lean#L225), [Minimax.UniformRates](lean/Calibration/Minimax.lean#L42) |
| Corollary 2.4 | Separation-dependent sample complexity | [Concrete.sharp](lean/Calibration/Concrete.lean#L236), [Complexity.Both](lean/Calibration/Complexity.lean#L28) |
| Lemma 3.1 | Interpolation on two supports | [Intervals.pair_support](lean/Calibration/Intervals.lean#L57) |
| Lemma 3.2 | Stability of an isolated minimum | [Moments.lemma_min](lean/Calibration/Moments.lean#L288) |
| Lemma 3.3 | Inversion of positive power sums | [Matching.power_inverse](lean/Calibration/Matching.lean#L918) |
| Lemma 3.4 | One-sided stability of separated factor matching | [Matching.separated_inverse](lean/Calibration/Matching.lean#L931) |
| Corollary 5.1 | Sharp divergence order along moment-matched paths | [Corollary.sharpchi](lean/Calibration/Corollary.lean#L124), [Measured.witness](lean/Calibration/Measured.lean#L35) |

The [proof map](docs/PROOF_MAP.md#discussion-and-certification) also covers the
sensor example, the limits of covariance identification and the fixed-sample
certificate for a fit computed from the same recordings.

## Which frequencies are used?

Section 3 fixes $Q=4m(n-1)+1$ measured directions from a grid of
$M=2m(m+1)(n-1)+1$ nodes. Each direction contributes $2^{m+1}-1$ frequencies.
The proof uses the larger grid to find a direction suitable for matching.
Section 6 evaluates all $M$ directions to compare dictionary pairs.

| $m$ at $n=2$ | Measured nodes $Q$ | Grid nodes $M$ | Measured frequencies | Section 6 frequencies |
|---:|---:|---:|---:|---:|
| 2 | 9 | 13 | 63 | 91 |
| 3 | 13 | 25 | 195 | 375 |
| 4 | 17 | 41 | 527 | 1,271 |
| 5 | 21 | 61 | 1,323 | 3,843 |

```python
from separation_adaptive_dictionary_calibration.model import bank, measured_bank

measured = measured_bank(5, n=2)  # First 21 nodes, as in Paper.nodes
full = bank(5)                    # All 61 nodes used for the numerical study
```

To select other measured nodes, pass the `indices` argument with $Q$ distinct one-based
indices in $1,\ldots,M$. Both grids use $t_i=i/(M+1)$. See the
[interpolation and covariance tests](tests/test_measured_bank.py).

## Numerical studies

The repository evaluates population features and full Gaussian mixture laws.
The [component check](scripts/verify_article.py) reconstructs all 409 pairs
used in the Pearson calculations and checks both directions of the
covariance comparison over all 6,288 matched component pairs.
All experiments are synthetic and deterministic.

| Study | Design | Result to reproduce |
|---|---|---|
| Collision | 448 feature comparisons, including 112 matched pairs evaluated under the full laws | At five sources, baseline fitted powers of 4.996 for feature discrepancy and 9.909 for forward Pearson divergence |
| Separation and resolution | 288 pairs varying two quantities independently, 16 local regressions | Resolution exponent between 1.976 and 2.024 across the 16 fits |
| Wider separation sweep | Nine pairs at five sources and fixed recovery distance near 0.0149737 | The numerical two-point sample threshold falls by a factor of about 4.53 million |

[![Normalized divergence at fixed recovery distances and the five-source sample threshold](artifacts/canonical_paper_export/figures/separation_scaling.png)](artifacts/canonical_paper_export/figures/separation_scaling.pdf)

The left panel uses the reference dictionary's separation. The right panel uses
the smaller separation in the pair. With exact divergence, the threshold
$N_{0.45}=0.405/\chi^2(P,P')$ is a **necessary** sample scale for reducing the
worst-case expected 95% confidence diameter below $0.45\rho_X$.
The plotted values use numerical integration. They do not prescribe a sufficient
training size or establish monotonicity for arbitrary dictionary pairs.

## Install and reproduce

Use Python 3.12 for the recorded dependency pins. From the repository root,
create a virtual environment with `python -m venv .venv`. Activate it with
`.venv\Scripts\Activate.ps1` in PowerShell or `source .venv/bin/activate` in bash.

```sh
python -m pip install -r requirements.txt
python -m pip install -e ".[dev]"
python scripts/validate_release.py
```

The validation command checks file integrity, runs the tests and replays
the archived results. To run individual steps or repeat the full computation,
use the commands below.

```sh
python -m pytest -q
python scripts/reproduce.py
python scripts/reproduce.py --recompute
```

Replay writes [Figures 1–5](docs/RESULT_PROVENANCE.md), one extra diagnostic
(`resolution`) and Tables 3–4 to `generated/replay/`. Each figure has PDF
and PNG versions. The columns `rho_reference` and `delta_reference` in
Table 4 give the powers in the two-sided bound. The fitted columns are
finite-grid regressions.
Full recomputation evaluates all quadratures, including multiprecision
checks, in a fresh subdirectory of `generated/recompute/`. Both leave the
[canonical export](artifacts/canonical_paper_export/) unchanged. The original
design table is specified by the path definitions in the [protocol](docs/NUMERICAL_PROTOCOL.md).
For direct invocations on Windows without activation, use
`.venv\Scripts\python.exe` in place of `python`.

## Lean proofs

Install Lean using [elan](https://github.com/leanprover/elan). With Git and Lake
on the path, run the following command from the repository root.

```sh
python scripts/check_lean.py
```

The first run downloads the pinned toolchain, Mathlib and its cache.
The checker builds the proof modules, verifies import coverage and examines
the transitive axioms of all project theorems. Run `lake env lean Inspect.lean`
inside `lean/` after the build to display the encoded statements and
the dependencies of the main proofs. The [root certificates](lean/Calibration/Examples.lean)
cover the four fixed shifts. The [certification lemma](lean/Calibration/Certification.lean) controls the
probability of issuing an incorrect certificate at a fixed sample size.
The fit can use the same observations. Applying the bound in Section 7.4
requires a feasible fit and an upper bound on the inverse stability constant. Python checks the numerical
quadratures and fitted slopes separately.

## Reproducibility guide

- [Methods and code](docs/METHOD_TO_CODE_MAP.md) links mathematical operations to implementations.
- [Result provenance](docs/RESULT_PROVENANCE.md) links paper displays to data and records numerical precision checks.
- [Scope and validation](docs/REPRODUCIBILITY_SCOPE.md) explains which checks recompute quantities and which read archived outputs.
- [Numerical protocol](docs/NUMERICAL_PROTOCOL.md) gives the design, thresholds and mesh settings.
- [File integrity](MANIFEST.sha256) lists SHA-256 hashes for the release snapshot.

## Citation and reuse

Please cite [*Separation-Dependent Inverse Stability and Minimax Calibration of Bernoulli–Gaussian Dictionaries*](https://arxiv.org/abs/2612.26997)
when using the results. No software license has been granted in this snapshot.
