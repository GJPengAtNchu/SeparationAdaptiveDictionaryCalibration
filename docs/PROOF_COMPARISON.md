# Comparing the paper and its Lean proofs

This guide follows the revised manuscript with three theorems in Section 2. All Lean names omit the prefix `Calibration.`. See the [proof map](PROOF_MAP.md) for definitions, hypotheses and coverage by source label. The checks in `lean/Inspect.lean` print definitions as well as theorem types.

## What is uniform in the statistical statements?

**Theorem 2.2.** [Bank.Holds and Bank.for_target](../lean/Calibration/Bank.lean) choose the inverse constant, then quantify over positive sample sizes. For each $N$ they give one measurable map of the empirical feature vector and its pointwise risk guarantee for all truths. The confidence level is quantified only after this choice. A single estimator works for all $0<\alpha<1$ and for all separations. Neither the estimator nor the radius uses a lower bound on the true gap.

The proof extracts the estimator once from the finite-net construction at a fixed auxiliary value $\alpha=1/2$. That construction uses $N^{-1/2}$ as its mesh and its point bound is independent of the auxiliary level. For each requested $\alpha$, only the coverage and diameter conclusions of the second invocation are used. This is a statement about one fixed sample size. Simultaneous coverage over a sequence of sample sizes needs a separate argument.

**Theorem 2.3.** [Concrete.sharp_uniform](../lean/Calibration/Concrete.lean) covers the factor multiset, ray multiset and both support sets. Unfold [Guarantees.UniformSharp](../lean/Calibration/Guarantees.lean), then [Minimax.UniformRates and RatesAt](../lean/Calibration/Minimax.lean). For each target the quantifiers are

$$
\exists\,\Delta_0,N_0,\ell_1,U_1\quad
\forall\,\alpha\in(0,1/2)\quad
\exists\,\ell_2,U_2\quad
\forall\,0\le\Delta\le\Delta_0,\ N\ge N_0 .
$$

Both risks are bounded above and below by $r_N(\Delta)$ times the indicated positive constants. The point loss uses $(\ell_1,U_1)$. Only the diameter constants $(\ell_2,U_2)$ may vary with $\alpha$. The two cutoffs depend on the angular path and its separation bound. The proof uses the testing comparison at $1/4$ once for the point constants and at the requested level for the diameter. For Corollary 2.4, the fixed-level [Full.sharp](../lean/Calibration/Full.lean) interface also provides sample-size comparisons. The minimax risks range over procedures using the entire sample.

## Inverse stability

| Paper step | Lean argument | What agrees |
|---|---|---|
| §2 and Lemma 3.1 | [Concrete.Class.model](../lean/Calibration/Concrete.lean) constructs the independent coordinates and allows a singular noise covariance. [Intervals.pair_support](../lean/Calibration/Intervals.lean) reduces interpolation on a subinterval of $(0,1]$ to a normalized interval. [Moments](../lean/Calibration/Moments.lean) uses weighted atomic lists and Rolle's theorem. | Coincident support points are allowed. The interpolation bound has no inverse gap between atoms. |
| §§3.2 and 3.4 | The paper interpolates conditional variance moments before computing cumulants. [Recurrence](../lean/Calibration/Recurrence.lean) and [AnyRow](../lean/Calibration/AnyRow.lean) work first with cumulants of the conditional variance on measured rows. [Curve.transfer](../lean/Calibration/Curve.lean) then interpolates weighted power-sum differences multiplied by $H^k$. | The polynomial has degree at most $2k(n-1)$ for $k\le 2m$. The same $Q=4m(n-1)+1$ nodes and $J=Q(2^{m+1}-1)$ frequencies suffice. The experiment in §6 evaluates all $M$ grid nodes. |
| §3.3, Lemma 3.2 | [Moments.isolated_minimum, lemma_min and activation_bound](../lean/Calibration/Moments.lean) use one factor $u-x$ per remaining support entry. [Variance.activation_from_radial](../lean/Calibration/Variance.lean) requests positive moments through $2K-1$. | At the smaller minimum every factor is at least the isolation gap. The polynomial and its product by $x-t'$ have degrees at most $2K-2$ and $2K-1$. This simplifies moment recovery without changing the number of radial observations. |
| §3.5, Lemma 3.3 | The paper bounds a signed integral with a generalized Vandermonde determinant and a Schur polynomial. [Nodes.signed_nodes](../lean/Calibration/Nodes.lean) and [Matching.uniform_power_inverse](../lean/Calibration/Matching.lean) use signed intervals, repeated Rolle arguments and polynomial evaluation bounds. | The same sorted matching has error at most $C\varepsilon^{1/m}$, even for lists with repetitions. |
| §3.5, Lemma 3.4 | In the small-displacement case the paper separates intervals and places zeros in their gaps. [Matching.separated_inverse](../lean/Calibration/Matching.lean) chooses a polynomial whose increments vanish on the other intervals and uses the mean value theorem. | Only the first dictionary must be separated. The bound is $C\varepsilon/\Delta_D^{m-1}$ for the same matching. |

The additional [tensor construction](../lean/Calibration/Tensor.lean) is independent of the measured-bank proof. Some auxiliary results allow orders through $2m+1$. The article's measured bank uses orders through $2m$.

## The expected feature error in Section 4

The paper integrates the union bound and uses $C_J=\int_0^\infty\min\{1,2J e^{-u^2/2}\}\,du$. [Upper.mean_error](../lean/Calibration/Upper.lean) proves the explicit alternative

$$
\mathbb E e_N\le\sqrt{2\log(2J)/N}.
$$

Let $S_j$ be a sum of $N$ independent centered feature errors, $e_N=\max_j |S_j|/N$, $b=2\log(2J)$ and $t=\sqrt{b/N}$. The inequality $1+x\le e^x$ yields

$$
Nt e_N + 1 \le b + e^{-b}\sum_{j=1}^J \big(e^{tS_j}+e^{-tS_j}\big).
$$

The last term has expectation at most $2J e^{-b+Nt^2/2}=1$. Divide by $Nt$ to get the stated result. This argument allows dependence between coordinates of the same recording. `Upper.meanConstant` is the explicit square-root logarithmic coefficient. The paper and Lean use different valid upper bounds. The confidence radius and the minimax exponents agree.

## Full-law lower bounds and numerical scope

- **§5.1.** The paper controls root motion by differentiating an inverse branch. [Roots](../lean/Calibration/Roots.lean) uses local analytic inverses and a product identity. [Angles.four_targets](../lean/Calibration/Angles.lean) supplies the gap and distance comparisons needed by the statistical proof. The rate argument only needs two-sided distance bounds.
- **§5.2.** The paper and [Cancellation.reversed_mixed_bound](../lean/Calibration/Cancellation.lean) apply the mean value theorem in $\eta$ to the $m$th scale derivative, then Taylor's theorem in $s$ to the density difference. Theorem applications use positive $s$ and both perturbation signs. The paper also writes the intermediate envelope for signed $s$.
- **§5.3.** The paper uses KL additivity and Pinsker. [Product.product_tv_sq](../lean/Calibration/Product.lean) uses the tensorized second likelihood moment and an event probability inequality. Both give $\mathrm{TV}^2\le N\chi^2/2$. [Testing](../lean/Calibration/Testing.lean) bounds point risk using the common part of two measures. The paper integrates the minimum of two densities. The factor $0.405$ in the necessary sample threshold in §6 is unchanged.
- **Corollary 5.1.** The fixed-shift proof in [FixedShift](../lean/Calibration/FixedShift.lean) uses the segment joining two real root lists for derivative control. Only the endpoints need matched moments. This also handles real factorizations with repeated roots in the shifted list. The paper assumes distinct roots for that list. Both directed Pearson divergences have the same positive finite normalized limit.
- **§§6–7.** The finite-divergence proof applies under a strict covariance comparison. Numerical tests check the recorded pairs and the quadrature diagnostics. They do not certify floating-point integration error. The covariance example gives an existence statement about a change in the empirical law. In §7.4, fixed-sample certification bounds the joint probability of issuing a false certificate. It does not provide conditional coverage given certification.
