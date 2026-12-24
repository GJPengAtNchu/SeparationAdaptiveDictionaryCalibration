# Paper-to-Lean proof map

*Separation-Dependent Inverse Stability and Minimax Calibration of Bernoulli–Gaussian Dictionaries*

## The nine named results

The table follows the revised manuscript. The LaTeX labels identify the results
across typesetting formats. Lean names omit `Calibration.`. Some comments in the
Lean sources retain earlier numbers. Follow the declaration names below when
comparing versions.

| Result and LaTeX label | Lean entry points | Scope |
|---|---|---|
| Theorem 2.1 · `thm:main` | [Concrete.upper](../lean/Calibration/Concrete.lean#L211), [Bank.all_four](../lean/Calibration/Bank.lean#L142) | Both inverse bounds use the same fixed bank. The activation probability has a Lipschitz bound. |
| Theorem 2.2 · `thm:separation` | [Concrete.upper](../lean/Calibration/Concrete.lean#L211), [Bank.Holds](../lean/Calibration/Bank.lean#L63) | Coverage, point risk, the samplewise diameter bound and the adaptive expected diameter hold for every positive sample size. |
| Theorem 2.3 · `thm:minimax` | [Concrete.sharp_uniform](../lean/Calibration/Concrete.lean#L225), [Minimax.UniformRates](../lean/Calibration/Minimax.lean#L42) | Both full-sample risks have matching bounds, including at zero separation. The cutoffs can be chosen before the confidence level. |
| Corollary 2.4 · `cor:sample-complexity` | [Concrete.sharp](../lean/Calibration/Concrete.lean#L236), [Complexity.Both](../lean/Calibration/Complexity.lean#L28), [Sample.complexity](../lean/Calibration/Sample.lean#L57) | The least positive sample sizes for point risk and honest diameter have the same order. |
| Lemma 3.1 · `lem:interp` | [Intervals.pair_support](../lean/Calibration/Intervals.lean#L57) | The bound is uniform over both finite supports, including overlapping supports and a singleton interval. |
| Lemma 3.2 · `lem:min` | [Moments.lemma_min](../lean/Calibration/Moments.lean#L288) | Moments of orders 1 through $2K-1$ control the position and mass of an isolated minimum. |
| Lemma 3.3 · `lem:power` | [Matching.power_inverse](../lean/Calibration/Matching.lean#L918) | Sorting gives the exponent $1/m$ for arbitrary distinct positive integer orders, including lists with repeated entries. |
| Lemma 3.4 · `lem:sep-match` | [Matching.separated_inverse](../lean/Calibration/Matching.lean#L931) | The same pairing attains the minimum of the two bounds under the cross-pair inequality. Only the first factor list needs a positive gap. |
| Corollary 5.1 · `cor:sharpchi` | [Corollary.sharpchi](../lean/Calibration/Corollary.lean#L124), [Measured.witness](../lean/Calibration/Measured.lean#L35) | Both perturbation signs, both Pearson directions, total variation, the measured feature discrepancy and the common positive limit at fixed shift. |

Theorems 2.1 and 2.2 share the proof of [Concrete.upper](../lean/Calibration/Concrete.lean#L211).
In the table, `Bank.Holds`, `Minimax.UniformRates`, `Complexity.Both` and
`Measured.witness` are definitions used to read or instantiate the linked theorems.
The [proof comparison](PROOF_COMPARISON.md) describes alternative arguments.

## Model, bank and statistical guarantees

**Model.** [Concrete.Class](../lean/Calibration/Concrete.lean) uses fixed
$m,n\geq2$, the gain interval and nonempty compact sets of activation
probabilities and symmetric positive semidefinite covariances.
`Class.Param` is the full product class. `Class.model` constructs the latent
model, including singular Gaussian noise. The source count is sometimes written
`k+1`. [Independent.Model.projection](../lean/Calibration/Independent.lean)
gives the projected Gaussian mixture after averaging over activation patterns. All four targets
use the attainable range of the original parameter class, even when risk and
coverage are evaluated on a separated subclass.

### Measured directions and experimental grid

The paper uses one finite construction. Put $M=2m(m+1)(n-1)+1$ and
$Q=4m(n-1)+1$. [Paper.nodes](../lean/Calibration/Paper.lean) chooses the
first $Q$ nodes $i/(M+1)$ and `Paper.nodes_subset` embeds them into the grid.
[Bank.all_four](../lean/Calibration/Bank.lean) works for any injective list
of $Q$ real nodes, including every fixed subset of that size. The empirical
procedures in `Paper.upper` use just these rows. Section 6 uses the full grid.

In `Full.sharp` the underlying minimax risks allow the entire sample.
The experiment uses an auxiliary set of directions as a witness for the
upper bounds. Its law and risks are independent of that choice.
`Paper.upper` supplies the separate attainment result with the stated $Q$.

### Theorem 2.1

- **Part (i)** (`eq:inverse`). [Paper.upper](../lean/Calibration/Paper.lean#L28)
  gives the frequency count (`eq:count`), the Lipschitz estimate for $p$ and the four
  instances of [Bank.Holds](../lean/Calibration/Bank.lean#L63).
  The `holder` field of [Upper.Inverse](../lean/Calibration/Upper.lean#L483)
  applies even to repeated factors. Nonnegative upper constants can always be
  enlarged to positive constants.
- **Part (ii)** (`eq:sep-inverse`). The `linear` field uses the gap of the
  first argument. Combining both fields gives the minimum in the paper.
  There is no gap assumption on the competing dictionary.

### Theorem 2.2

For each $N\geq1$, [Bank.for_target](../lean/Calibration/Bank.lean) chooses one
measurable estimator before quantifying over $0<\alpha<1$. The construction
uses the same frequencies for every separation class.

- **Part (i)** (`eq:radius`, `eq:uniform-coverage`).
  [Upper.honest](../lean/Calibration/Upper.lean#L305) uses the simultaneous
  radius $\sqrt{2\log(2J/\alpha)/N}$. The `region` definition projects the
  compatible parameters into the target space.
- **Part (ii)** (`eq:min-distance-estimator`, `eq:sep-adapt-est`).
  [Upper.adaptive](../lean/Calibration/Upper.lean#L582) constructs a finite
  $N^{-1/2}$-net fit. [Upper.measurable_fit](../lean/Calibration/Upper.lean#L192)
  prefers the head on a tie. [Upper.point_upper](../lean/Calibration/Upper.lean#L495)
  works for any measurable minimizer satisfying the net and comparison
  conditions. It uses the true gap, including zero.
- **Part (iii)** (`eq:diam`, `eq:sep-adapt-conf`).
  [Upper.diameter_global](../lean/Calibration/Upper.lean#L45) and
  [Upper.confidence_upper](../lean/Calibration/Upper.lean#L523) give the
  samplewise bound and the expected rate. The region has diameter zero when
  empty. [Upper.cosine_adaptive](../lean/Calibration/Upper.lean#L741) combines
  these conclusions with coverage for the empirical cosine means.

### Theorem 2.3 and Corollary 2.4

[Concrete.sharp_uniform](../lean/Calibration/Concrete.lean#L225) assumes an
admissible positive definite covariance. [Minimax.RatesAt and UniformRates](../lean/Calibration/Minimax.lean#L32)
give the two full-sample bounds (`eq:sep-est-minimax`, `eq:sep-conf-minimax`).
For each target the cutoffs and point-risk constants precede the choice of
$\alpha\in(0,1/2)$. The diameter constants may depend on it. Common cutoffs
for all four targets follow by taking the smallest separation cutoff and
largest sample cutoff. Zero separation gives `eq:rate`.

For each fixed level, [Concrete.sharp](../lean/Calibration/Concrete.lean#L236)
packages both risks and their sample sizes via [Paper.RatesAndSizes](../lean/Calibration/Paper.lean).
[Complexity.Uniform and Both](../lean/Calibration/Complexity.lean#L22)
use the least **positive integer** attaining each tolerance, including for
expected honest diameter. [Rates.work](../lean/Calibration/Rates.lean#L17)
equals $\tau^{-2}\max\{\Delta,\tau\}^{-2(m-1)}$ (`eq:sep-sample-complexity`).
To use the very same $\Delta_0$ as in Theorem 2.3, apply
[Sample.complexity](../lean/Calibration/Sample.lean#L57) to each pair of
bounds in `RatesAt` at that cutoff with [risk monotonicity](../lean/Calibration/Monotone.lean).
The fixed-level wrapper `Complexity.Both` leaves the cutoff existential.

## Proof ingredients

The following links trace the arguments behind the nine results. For Lemmas
3.1 and 3.2, [Moments.Law](../lean/Calibration/Moments.lean) represents a
finite law by a distinguished atom, the remaining atoms and their weights.
Listing each support point once turns the integrals into the weighted sums.
Equal mass cancels the constant term. In Lemmas 3.3 and 3.4 the bounds hold
for every index of one sorting permutation. Taking the maximum gives the
displayed inequalities.

| Paper result | Lean entry points | Scope |
|---|---|---|
| Section 2, `eq:model` | [Independent.Model, Model.projection, sources_of_mutual](../lean/Calibration/Independent.lean) | Centered Gaussian noise is specified by every scalar projection. Independence, characteristic-function factorization and uniqueness give the projected subset mixture, allowing zero noise variance. |
| `eq:metric`, `eq:dictmetric_equiv`, `eq:factor-gap` | [Metrics.dictionary_equivalence](../lean/Calibration/Metrics.lean), [Targets.factor_multiset_eq_iff, compact_class](../lean/Calibration/Targets.lean), [Support](../lean/Calibration/Support.lean) | Signed permutations, bottleneck metrics, normalization, Hausdorff supports and compact separated classes. |
| `eq:estrisk`, `eq:honest`, `eq:risk` | [Testing.pointMinimax, Honest, diameterMinimax](../lean/Calibration/Testing.lean) | Measurable full-sample decisions in the attainable target range. Honesty includes membership and diameter measurability. Open-hit measurability is proved separately for the constructed region. |
| Lemmas 3.1 and 3.2, `lem:interp`, `lem:min` | [Intervals.pair_support](../lean/Calibration/Intervals.lean), [Moments.lemma_interp, lemma_min, isolated_minimum](../lean/Calibration/Moments.lean), [Variance.smooth_interp, uniform_moment_lift, activation_from_radial](../lean/Calibration/Variance.lean) | Interpolation on every compact interval in (0,1], including singletons. Finite atoms and weights are represented by lists and weighted sums. The isolated-minimum bound and its use in activation recovery both take positive moments through $2K-1$. |
| Section 3, `eq:frame` and moment transfer | [Curve.degree_difference, transfer](../lean/Calibration/Curve.lean), [Bank.fits, transport](../lean/Calibration/Bank.lean) | The scaled polynomial has degree at most $4m(n-1)$. The inverse estimate uses only the measured discrepancy. |
| Section 3, scalar reduction | [Directions.direct_bank](../lean/Calibration/Directions.lean), [Features](../lean/Calibration/Features.lean), [Cumulants.consecutive_nonvanishing, uniform_choice](../lean/Calibration/Cumulants.lean), [Recurrence.selected_moments](../lean/Calibration/Recurrence.lean) | `Cumulants.choice_one` fixes $k_1=2$. For $2\le j\le m$, `choice_range` and `choice_bounds` give $k_j\in\{2j-1,2j\}$ and $k_j\le 2m$. `uniform_choice` gives a common positive lower bound. |
| Lemmas 3.3 and 3.4, `lem:power`, `lem:sep-match` | [Nodes.signed_nodes](../lean/Calibration/Nodes.lean), [Matching.power_inverse, separated_inverse, inverse_from_projections](../lean/Calibration/Matching.lean), [Direct.inverse](../lean/Calibration/Direct.lean) | Includes sorting, arbitrary repeats and lifting through the cross-pair projection bound. |
| Section 4, `eq:hoeff` and `eq:mean-feature-error` | [Bounded.centered_subgaussian](../lean/Calibration/Bounded.lean), [Upper.bank_tail, mean_error and cosine_upper](../lean/Calibration/Upper.lean) | Concentration needs independence across recordings only. The proof comparison explains the different constants for the mean. |
| Section 5.1, `eq:match`, `eq:sep-path-gap`, `eq:lowersep` | [Roots.branches](../lean/Calibration/Roots.lean), [Branches.angular_family](../lean/Calibration/Branches.lean), [Angles.four_targets](../lean/Calibration/Angles.lean), [Cancellation.power_sum_match, characteristic_match](../lean/Calibration/Cancellation.lean) | Analytic simple-root branches, quantitative displacements and gaps, distances for all four targets, low-order power sums and angular characteristic-function derivatives. |
| Section 5.2, `eq:logcf` through `eq:chi` | [Cancellation.angular_fourier_transfer, reversed_mixed_bound, pearson_from_inversion](../lean/Calibration/Cancellation.lean), [Likelihood.raw_ratio](../lean/Calibration/Likelihood.lean), [Information.alternatives_from_inversion](../lean/Calibration/Information.lean) | The density inputs for the minimax path follow from Full.regular. The cancellation, differentiation under an integral, Taylor estimate, Gaussian integrability, likelihood conversion and Pearson upper bound are proved. |
| Section 5.3, `eq:producttv`, `eq:honesty-lower`, `eq:sep-choice` | [Product.product_tv_sq, minimax_iid](../lean/Calibration/Product.lean), [Testing](../lean/Calibration/Testing.lean), [Path.design](../lean/Calibration/Path.lean) | Measure-theoretic testing, product laws and the joint choice of scale and perturbation. No Gaussian density hypothesis is needed for these generic implications. |
| Theorem 2.3, lower bounds and zero threshold | [Minimax.sharp_rates_uniform](../lean/Calibration/Minimax.lean), [AngularLower.alternatives](../lean/Calibration/AngularLower.lean), [Guarantees.uniform_all_four](../lean/Calibration/Guarantees.lean), [Unrestricted.sharp](../lean/Calibration/Unrestricted.lean) | The angular path supplies alternatives for each target. Reindexing recovers the original parameter class at threshold zero. |
| Section 5.4, `eq:sep-sample-complexity` | [Rates.rate_le_iff, least_size](../lean/Calibration/Rates.lean), [Monotone](../lean/Calibration/Monotone.lean), [Sample.complexity](../lean/Calibration/Sample.lean), [Complexity.from_sharp](../lean/Calibration/Complexity.lean) | Exact inversion of the rate function. For both actual minimax risks the least positive sample sizes are bounded up to constants in [Full.sharp](../lean/Calibration/Full.lean). The proof handles the finite prefix of sample sizes. |
| Section 6.4, `eq:pairbound` | [PairBound.pairbound, restricted, necessary](../lean/Calibration/PairBound.lean) | The two-point inequality with the positive part applies to the unrestricted and restricted criteria. At 95% coverage, improving the diameter strictly below 0.45 times the pair distance requires more than 0.405 divided by the exact positive finite divergence. |
| Section 6, fixed shifts | [Examples.two through Examples.five](../lean/Calibration/Examples.lean), [Application.design](../lean/Calibration/Application.lean), [Measured.comparison](../lean/Calibration/Measured.lean) | The four certified root lists give fixed shifts for the measured subset and the full grid at the same radial scale. |

## How the lower-bound assumptions are discharged

The proof in [Full.lean](../lean/Calibration/Full.lean) uses `Unrestricted` to vary a dictionary at fixed activation probability and covariance. `PositiveNoise` supplies a parameter with a positive definite noise covariance. These express the full-class model and the lower-bound condition of the paper. A generic compact subfamily could exclude the necessary angular dictionaries.

1. [Factor.square](../lean/Calibration/Factor.lean) and [Whitening.exists_map](../lean/Calibration/Whitening.lean) construct the common change of coordinates. [Gaussian.char](../lean/Calibration/Gaussian.lean) and [Mixture.density](../lean/Calibration/Mixture.lean) identify the resulting finite Gaussian mixture by characteristic functions.
2. [Inversion](../lean/Calibration/Inversion.lean) derives the angular Fourier transform and inversion formula, including the frequency scaling. [Frequency.angular_inputs](../lean/Calibration/Frequency.lean) supplies measurability and integrable bounds.
3. [Spectral](../lean/Calibration/Spectral.lean) and [Window.bounds](../lean/Calibration/Window.lean) control the component precisions and the all-active normalization. [Smooth.jets](../lean/Calibration/Smooth.lean) and [Envelope.compact_mixture](../lean/Calibration/Envelope.lean) give the uniform mixed-derivative estimate.
4. [Bridge.density](../lean/Calibration/Bridge.lean) constructs the analytic data. [Full.regular](../lean/Calibration/Full.lean) applies this construction to the actual model. [Paper.sharp](../lean/Calibration/Paper.lean) then yields the two-sided results in `Full.sharp`. The minimax lower bound needs only positive small perturbations.

## Corollary 5.1 and the information scale

[Realization.Path](../lean/Calibration/Realization.lean) fixes the activation and noise covariance throughout the comparison. The same representatives are used for every feature bank. The local bounds are `eq:sep-sharp-chi`. The subsequent `eq:sep-information` follows from the joint bounds. `Corollary.sharpchi` quantifies over any finite cosine bank equipped with the required inverse bounds. [Measured.witness](../lean/Calibration/Measured.lean) supplies these for the measured nodes. [BothBanks.direct](../lean/Calibration/BothBanks.lean) supplies them for all $M$ nodes.

1. **Local orders.** [Corollary.uniform](../lean/Calibration/Corollary.lean) applies the density construction to the analytic root list at $b$ and $-b$. Taking the smaller scale cutoff and the larger upper constant makes both comparisons uniform. The shared rectangle is chosen before the bank. [Divergence.Sharp](../lean/Calibration/Divergence.lean) places feature distance and twice TV between positive constant multiples of $r=|\eta|s^m$. Each Pearson divergence lies between the corresponding multiples of $r^2$. [Divergence.Joint](../lean/Calibration/Divergence.lean) gives the two bounds in terms of $\rho_X^2\Delta_X^{2(m-1)}$.
2. **Fixed shifts.** [FixedGeometry.shifted](../lean/Calibration/FixedGeometry.lean) proves cross-list separation and power-sum matching. [Corollary.fixed](../lean/Calibration/FixedShift.lean) interpolates the two root lists on a line segment to control the derivatives. The polynomial identity is imposed only at the endpoints. This covers fixed shifts outside the local interval.
3. **Limit.** [Endpoint.matching, collapse and limit](../lean/Calibration/Endpoint.lean) yield matching derivatives at zero, a common positive limiting density, and the domination required by [Cancellation.fixed_pearson_limit](../lean/Calibration/Cancellation.lean). A maximizing cosine coordinate supplies the positive lower bound. [Pearson.eq](../lean/Calibration/Pearson.lean) identifies the integrals after whitening with the Radon–Nikodym formula on the original sample space. The two directed limits use the same real number $L>0$.
4. **Experimental parameters.** Exact rational evaluations bracket the real roots for the shifts 0.25, 0.12, 0.06 and 0.025 at two through five sources. [Measured.comparison](../lean/Calibration/Measured.lean) connects the root certificate to the $Q$-node and $M$-node feature comparisons on the same angular path. The theorem gives an asymptotic comparison without specifying the finite scale at which a particular fitted slope is accurate.

## Numerical study

**Section 6.2, footnote on the finiteness of Pearson divergences.** [FiniteRatio.both](../lean/Calibration/FiniteRatio.lean) takes two parameters with common $p$ and $\Sigma$. Its numerical premise is $m\rho_X<b$, with $bI\preceq\Sigma$. It obtains an optimal permutation and reindexes the second density over activation subsets. The Frobenius estimate bounds the difference of the subset signal sums. The noise term cancels in this difference. A completed square establishes the strict precision comparison without assuming that the covariance operators commute. The Gaussian ratio is a scalar multiple of an integrable Gaussian. The inequality $2tu-t^2v\leq u^2/v$ for $v>0$ gives the weighted mixture bound. The proof returns both directed `PairBound.FinitePearson` statements for the original laws. `study_floor` and `study` specialize to the three noise forms at $b=0.30$. Applying the strict sample threshold also requires positive divergence. For strictly positive factor distance, `study_positive` obtains positivity in both directions by full-law identification and the one-observation total variation bound. Its output supplies the divergence hypotheses of `PairBound.necessary`.

The necessary threshold in Section 6.4 uses exact divergence. The
[reproducibility checks](REPRODUCIBILITY_SCOPE.md) treat quadrature, rounding,
fitted slopes and plots separately. Lean does not certify their numerical error.

## Discussion and certification

### Section 7.1

[Splitting.vibration](../lean/Calibration/Splitting.lean#L108) treats the
symmetric sensor example. The minimax comparison uses a different pair, the
moment-matched angular dictionaries in Section 5.1. [Gain.ratio](../lean/Calibration/Gain.lean#L28)
compares zero separation with one threshold. The displayed ratio for arbitrary
$\Delta_1\leq\Delta_2$ follows by dividing the two uniform bounds in Corollary
2.4. The factor 16 for three sources applies to the sample-size scale, up to
the comparison constants for the actual integer minima.

### Section 7.2

[Optimality.holder](../lean/Calibration/Optimality.lean#L22) transfers the
inverse bound to total variation. [Optimality.sharp](../lean/Calibration/Optimality.lean#L40)
uses a full class with an admissible positive definite covariance to rule out
any larger exponent for total variation or a fixed finite family of bounded
measurable functions. [Covariance.centered_identity and identification](../lean/Calibration/Covariance.lean)
give the full-law covariance result. [Hankel.measured_span](../lean/Calibration/Hankel.lean#L86)
and [Hankel.measured_iff](../lean/Calibration/Visibility.lean#L36) characterize
the anti-diagonal sums seen by the population bank.

At fixed $D,p$, [BlindCovariance.dim_two](../lean/Calibration/BlindCovariance.lean) uses the measured grid and symmetry to identify the whole covariance when $n=2$. For each $n\ge3$, the same file constructs a compact class with fixed unit columns and $p=1/2$. The perturbation has entries $1$ at $(1,3),(3,1)$ and $-2$ at $(2,2)$. Its mixed form on two unnormalized rows is $(t-u)^2$. Scaling the identity by one plus the operator norm keeps the entire segment admissible. The two endpoints have identical population features to the midpoint. Strict convexity at sums and differences of two distinct frequencies forces at least one endpoint to have a different mixed cosine moment from the midpoint. [Empirical.recover](../lean/Calibration/Empirical.lean) transfers this difference to the joint law of the sample means for every positive sample size. The same endpoint works for all sample sizes for the chosen bank. This is an existence result. It does not claim that all blind perturbations change all empirical laws.

### Sections 7.3 and 7.4

The statistical guarantees do not imply that a local fit minimizes the
discrepancy globally. The certificate in Section 7.4 uses feasibility.
[Certification.attained, measurable_certificate and fixed_sample](../lean/Calibration/Certification.lean)
cover attainment for a nonempty region, measurability and the joint
probability of issuing an incorrect certificate at fixed $N$. The fit may use
the same observations. An empty band issues no certificate.

For a feasible fit, the bound using its own gap follows from Theorem 2.1 with
the fit as the first argument and feature distance at most $2h_N$.
[Certification.false_certificate](../lean/Calibration/Certification.lean) allows a
conservative decision based on such a bound. This bound and the two-threshold
ratio in Section 7.1 follow by direct application of the linked results.
There is no separate Lean declaration for either display.
The guarantee is unconditional and fixed-sample. It gives no conditional error
bound among certified fits or simultaneous guarantee over repeated checks.

## Further formalized results

**Sections 1, 4 and 6.** [Splitting](../lean/Calibration/Splitting.lean) proves the sensor difference identity, column displacement, $s\le\Delta_X(D_s)\le4s$ for $0\le s\le1$, and invariance of the full law under the swap. It relates the population feature to the response along a dictionary path. Evenness and Taylor's theorem give a vanishing first derivative and an $O(s^2)$ bound at fixed frequency, both for the vibration example and for the symmetric split on the experimental grid. The near-split second-power change is an identity. The fitted slope is empirical. [Restricted.replace](../lean/Calibration/Restricted.lean) preserves membership and open-hit measurability, coverage and diameter under singleton replacement. [Restricted.known](../lean/Calibration/Restricted.lean) applies the upper theorem with the compact nonempty subtype as the parameter space. Its decision ranges are the images of that subtype. Honesty in this variant is on the specified subclass.

The [tensor construction](../lean/Calibration/Tensor.lean) is an independent
alternative. The measured-bank statements above use the polynomial grid.

## Verification scope

Run `python scripts/check_lean.py` from the repository root to compile the
project and audit dependencies. [Audit.lean](../lean/Audit.lean) checks the
required declarations and the transitive axioms of all project proofs.
[Inspect.lean](../lean/Inspect.lean) displays selected types and definitions.
A successful build checks the formal statements under their encoded hypotheses.
The correspondence with the paper rests on the mathematical comparisons above.
