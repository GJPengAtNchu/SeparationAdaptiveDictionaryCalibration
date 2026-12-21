# Separation-Dependent Inverse Stability and Minimax Calibration of Bernoulli–Gaussian Dictionaries

This repository accompanies the paper of the same title. It contains the
numerical studies in Section 6, the underlying data for the figures and
tables, and [Lean 4 proofs](lean/README.md) corresponding to the paper's
two theorems, four lemmas and two corollaries. The
[proof comparison](docs/PROOF_COMPARISON.md) explains how the arguments
differ and which constants can be chosen independently of the confidence level.

| Result | Lean entry point |
|---|---|
| Product model with possibly singular Gaussian noise | [Concrete.upper and Concrete.sharp](lean/Calibration/Concrete.lean) |
| Vibration example and symmetric splitting | [Splitting](lean/Calibration/Splitting.lean) |
| Nonempty regions and known separation | [Restricted.replace and Restricted.known](lean/Calibration/Restricted.lean) |
| Finite Pearson divergence in both directions | [FiniteRatio.both and FiniteRatio.study](lean/Calibration/FiniteRatio.lean) |
| Covariance recovery in dimension two and empirical laws in higher dimensions | [BlindCovariance](lean/Calibration/BlindCovariance.lean) |
| Finite-feature inverse estimates and adaptive inference | [Paper.upper](lean/Calibration/Paper.lean) |
| One estimator for all confidence levels and the logarithmic expected feature bound | [Bank.Holds](lean/Calibration/Bank.lean) and [Upper.mean_error](lean/Calibration/Upper.lean) |
| Common separation and sample cutoffs for every confidence level above one half | [Concrete.sharp_uniform](lean/Calibration/Concrete.lean) |
| Minimax rates and sample complexity | [Full.sharp](lean/Calibration/Full.lean) |
| Unrestricted point risk and confidence diameter | [Unrestricted.upper and Unrestricted.sharp](lean/Calibration/Unrestricted.lean) |
| Interpolation from measured directions | [Curve.transfer](lean/Calibration/Curve.lean) and [Bank.transport](lean/Calibration/Bank.lean) |
| Divergence orders and the common positive limit | [Corollary.sharpchi](lean/Calibration/Corollary.lean) |
| Matched paths on the measured subset and the full grid | [Measured.comparison](lean/Calibration/Measured.lean) |
| Ratio of least sample sizes | [Gain.ratio](lean/Calibration/Gain.lean) |
| Fixed-sample certification of a fitted target | [Certification.fixed_sample](lean/Calibration/Certification.lean) |
| Noise covariance at fixed dictionary and activation | [Hankel.measured_iff](lean/Calibration/Visibility.lean) |

The [proof map](docs/PROOF_MAP.md) gives the assumptions, alternative proof
arguments and correspondence with the manuscript.

## What separation buys

We observe independent noisy mixtures of a fixed number of sources with a
common unknown activation probability. Column permutations and sign flips
leave the law unchanged. The natural recovery target is therefore the multiset
of factors $X_j=d_jd_j^\top$. Two distances play different roles.

- $\Delta_X(D)$ is the smallest distance between two factors **within** a dictionary.
- $\rho_X$ measures the largest matched factor error **between** two dictionaries,
  minimized over permutations.

For sufficiently small class thresholds $\Delta$ and large sample sizes $N$,
the paper obtains the following minimax scale on $\Delta_X(D)\geq\Delta$.

$$
r_N(\Delta)=\frac{N^{-1/2}}{\max\{\Delta,N^{-1/(2m)}\}^{m-1}}.
$$

This applies to expected estimation error and to expected honest confidence
diameter at a fixed confidence level above one half. Matching lower bounds
require an admissible positive definite noise covariance. The finite-feature
procedures adapt to unknown separation. Their construction establishes
attainability without a computational efficiency guarantee.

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
It allows a fit computed from the same observations. Computing a tight bound
on the worst compatible error remains open. Python checks the numerical
quadratures and fitted slopes separately.

## Reproducibility guide

- [Methods and code](docs/METHOD_TO_CODE_MAP.md) links mathematical operations to implementations.
- [Result provenance](docs/RESULT_PROVENANCE.md) links paper displays to data and records numerical precision checks.
- [Scope and validation](docs/REPRODUCIBILITY_SCOPE.md) explains which checks recompute quantities and which read archived outputs.
- [Numerical protocol](docs/NUMERICAL_PROTOCOL.md) gives the design, thresholds and mesh settings.
- [File integrity](MANIFEST.sha256) lists SHA-256 hashes for the release snapshot.

## Citation and reuse

Please cite *Separation-Dependent Inverse Stability and Minimax Calibration of Bernoulli–Gaussian Dictionaries*
when using the results. No software license has been granted in this snapshot.
