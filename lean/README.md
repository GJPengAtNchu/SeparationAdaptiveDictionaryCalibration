# Lean 4 proofs

The project formalizes the named mathematical results of *Separation-Dependent Inverse Stability and Minimax Calibration of Bernoulli–Gaussian Dictionaries*. For Theorems 2.1–2.3 and Corollary 2.4, start with [Concrete.upper, Concrete.sharp_uniform and Concrete.sharp](Calibration/Concrete.lean). For Corollary 5.1, use [Corollary.sharpchi](Calibration/Corollary.lean) with [Measured.witness](Calibration/Measured.lean). The [proof map](../docs/PROOF_MAP.md) records the precise scope, including the use of finite atomic laws for Lemmas 3.1 and 3.2.

## Check the project

Install [elan](https://github.com/leanprover/elan) and Git. The project pins Lean 4.19.0 and Mathlib v4.19.0. From the repository root, run the following command. Python needs only the standard library for this step.

```sh
python scripts/check_lean.py
```

The first run requires network access and several GB of disk space. The script requests the cache for the direct Mathlib imports and their dependencies. Use `--skip-cache` if those dependencies are already available. The Python numerical suite and the Lean toolchain can run independently.

The manual equivalent, from this directory, uses the full Mathlib cache.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The [aggregate import](Calibration.lean) lists every module. The Python wrapper checks that list against the source tree before compiling. [Audit.lean](Audit.lean) traverses the proof dependencies of theorem declarations from the project, including private helpers. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The displayed count includes generated declarations and auxiliary results. It is not a count of the paper's named results or a percentage of the paper verified.

## Quantifiers and estimates

Read the [proof comparison](../docs/PROOF_COMPARISON.md) alongside the [paper map](../docs/PROOF_MAP.md).
For a fixed sample size, [Bank.Holds](Calibration/Bank.lean) chooses the
estimator before the confidence level. [Upper.mean_error](Calibration/Upper.lean)
bounds the expected feature error by $\sqrt{2\log(2J)/N}$ for a nonempty bank.
[Minimax.UniformRates](Calibration/Minimax.lean) spells out which constants
may depend on the level. [Concrete.sharp_uniform](Calibration/Concrete.lean)
instantiates this statement for each of the four calibration targets.
The fixed-level theorems remain available for the sample-size conclusions.

## Inspect the statements

After building, run the following command in this directory.

```sh
lake env lean Inspect.lean
```

[Inspect.lean](Inspect.lean) displays the types of the principal theorems,
the comparison and limit definitions, and the axioms of selected proofs.
[Audit.lean](Audit.lean) also fails if a required theorem disappears from the
imported project. Its list includes the measured-bank inverse, the explicit grid embedding,
the fixed-shift comparison, the sample-size ratio, the covariance equivalence and fixed-sample certification.

Inside an editor with Lean support, open the declarations below. Each name has prefix `Calibration.`. Inspect the definitions as well as the outer theorems.

| Declaration | Reading guide |
|---|---|
| [Concrete.Class.model, Concrete.upper and Concrete.sharp](Calibration/Concrete.lean) | Product parameter class, independent coordinates, spectral noise construction and all four statistical targets |
| [FiniteRatio.both and FiniteRatio.study_positive](Calibration/FiniteRatio.lean) | Common activation probability and noise covariance, with an exact bound on the factor distance |
| [Empirical.recover](Calibration/Empirical.lean) | Mixed second moments of the original cosines from the distribution of their empirical means |
| [BlindCovariance.dim_two and BlindCovariance.distinguish](Calibration/BlindCovariance.lean) | Uniqueness in dimension two and a counterexample for every larger dimension |
| [Restricted.replace and Restricted.known](Calibration/Restricted.lean) | Measurable nonempty fallback and all four target ranges for known separation |
| [Splitting.vibration, exact_split and near_split](Calibration/Splitting.lean) | Quadratic bounds for the sensor and exact-split paths and the near-split identity |
| [Independent.Model](Calibration/Independent.lean) | Latent random variables, gains, activation probabilities, covariance operator and distributional hypotheses |
| [Bank.Holds](Calibration/Bank.lean) | Meaning of the inverse estimate, feature-based decision, uniform coverage, expected losses and subclass risks |
| [Paper.upper](Calibration/Paper.lean) | One explicit bank of the stated size for all four targets |
| [AngularLower.Regular](Calibration/AngularLower.lean) | Analytic interface for the lower-bound argument, discharged by Full.regular |
| [Guarantees.Sharp](Calibration/Guarantees.lean) | Choice of constants and cutoffs before quantifying over separation and sample size |
| [Complexity.Both](Calibration/Complexity.lean) | Least positive sample sizes for expected point error and confidence diameter |
| [Paper.sharp](Calibration/Paper.lean) | Conditional lower and upper bounds with an explicit analytic interface |
| [Unrestricted.sharp](Calibration/Unrestricted.lean) | Both minimax risks over the original parameter type |
| [Corollary.sharpchi](Calibration/Corollary.lean) | Uniform two-sided neighbourhood and fixed real factorizations of arbitrary nonzero shifts |
| [Divergence.Sharp and Joint](Calibration/Divergence.lean) | Inequalities in the original observation space, including absolute continuity and square integrability |
| [Corollary.Fixed](Calibration/FixedShift.lean) | Common strictly positive finite limit of the two normalized Pearson divergences |
| [Curve.transfer](Calibration/Curve.lean) | Interpolation of scaled projected sums from $4m(n-1)+1$ distinct nodes |
| [Measured.comparison](Calibration/Measured.lean) | The experimental shifts in Corollary 5.1 on the measured subset and the full experimental grid |
| [Gain.ratio](Calibration/Gain.lean) | Section 7.1, zero versus one threshold. Divide the uniform bounds in Corollary 2.4 for two arbitrary thresholds. |
| [Hankel.measured_iff](Calibration/Visibility.lean) | Identical population means at fixed dictionary and activation exactly when the covariance difference is orthogonal to the Hankel space |
| [Certification.attained, measurable_certificate, false_certificate, fixed_sample](Calibration/Certification.lean) | Section 7.4, attained maximum, Borel decision and joint risk bound for a same-sample fit |
| [Application.both](Calibration/Application.lean) | Additional full-grid and tensor comparison outside the paper |

[Full.regular](Calibration/Full.lean) constructs the required analytic input.
[Full.sharp](Calibration/Full.lean) is the final statistical theorem for a full dictionary class admitting a positive definite noise covariance. The intermediate theorem `Paper.sharp` accepts the analytic input explicitly, which also allows it to be used with other submodels.

The axiom check certifies the dependencies of the proof terms. Authors should still compare the encoded model, target metrics, loss definitions and quantifiers with the manuscript. The numerical integration rules, floating-point results and statistical fits are outside the Lean claim.

## Extending the formalization

Add source files under `Calibration/` and include one corresponding import in `Calibration.lean` in path order. Keep the model interface and theorem statements available for comparison. Rerun the checks and update the proof map. Refresh the repository manifest after reviewing the changes. Do not commit the local `.lake/` tree.
