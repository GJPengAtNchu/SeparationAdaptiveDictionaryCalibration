# Separation-Adaptive Minimax Calibration of Bernoulli–Gaussian Dictionaries

This repository accompanies the paper of the same title. It contains the
numerical studies in Section 6, the underlying data for the figures and
tables, and [Lean 4 proofs](lean/README.md) corresponding to the paper's
two theorems, four lemmas and two corollaries.

| Result | Lean entry point |
|---|---|
| Finite-feature inverse estimates and adaptive inference | [Paper.upper](lean/Calibration/Paper.lean) |
| Minimax rates and sample complexity | [Full.sharp](lean/Calibration/Full.lean) |
| Unrestricted point risk and confidence diameter | [Unrestricted.upper and Unrestricted.sharp](lean/Calibration/Unrestricted.lean) |
| Divergence orders and the common positive limit | [Corollary.sharpchi](lean/Calibration/Corollary.lean) |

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

## Numerical studies

The repository evaluates population features and full Gaussian mixture laws.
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

Replay writes four PDF/PNG pairs and two fitted tables to `generated/replay/`.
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
cover the four fixed shifts. The numerical quadratures and fitted slopes
are checked separately in Python.

## Reproducibility guide

- [Methods and code](docs/METHOD_TO_CODE_MAP.md) links mathematical operations to implementations.
- [Result provenance](docs/RESULT_PROVENANCE.md) links paper displays to data and records numerical precision checks.
- [Scope and validation](docs/REPRODUCIBILITY_SCOPE.md) explains which checks recompute quantities and which read archived outputs.
- [Numerical protocol](docs/NUMERICAL_PROTOCOL.md) gives the design, thresholds and mesh settings.
- [File integrity](MANIFEST.sha256) lists SHA-256 hashes for the release snapshot.

## Citation and reuse

Please cite *Separation-Adaptive Minimax Calibration of Bernoulli–Gaussian Dictionaries*
when using the results. No software license has been granted in this snapshot.
