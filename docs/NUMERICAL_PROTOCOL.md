# Numerical protocol for Section 6

The experiments in *Separation-Dependent Inverse Stability and Minimax Calibration of Bernoulli–Gaussian Dictionaries* evaluate population features and divergences between pairs of full observation laws. Figures 1–5 are `transition`, `geometry`, `population`, `raw_scaling` and `separation_scaling`. The manuscript also reports two fitted slope tables and a path-definition table. The archive includes the additional `resolution` plot and diagnostic tables.

## Running the studies

From the repository root in a Python 3.11+ virtual environment, run the following commands without Python's `-O` flag, since the numerical checks use assertions.

```sh
python -m pip install -e ".[dev]"
python -m pytest -q
python scripts/reproduce.py
```

The default command verifies the [archived CSVs](../artifacts/canonical_paper_export/results/) and renders six PDF/PNG pairs in `generated/replay/figures/`. It writes the baseline estimates to three decimals in `generated/replay/tables/population_slopes.csv` and `generated/replay/tables/separation_slopes.csv`. The three verifiers can also run independently.

```sh
python scripts/verify_tables.py
python scripts/verify_separation.py
python scripts/verify_article.py
```

To evaluate the integrals again, including all multiprecision comparisons, use the following command.

```sh
python scripts/reproduce.py --recompute
```

This creates a new subdirectory of `generated/recompute/` for each run. Its `results/` subdirectory contains the 13 recalculated CSV files. The code generates them from the model and design parameters before comparing them with the archive. It also produces `figures/` and `tables/` from the new records. Both modes leave the canonical exports unchanged. An interrupted full run may leave partial outputs in its own subdirectory.

The [pinned dependencies](../requirements.txt) record the original fixed-perturbation environment with Python 3.12.10 on Windows. To use those versions, run `python -m pip install -r requirements.txt` before the editable installation. The package metadata accepts a wider range of versions. The checks in this document report values from the archived rows. Small differences across numerical libraries, CPUs, and graphics backends are expected.

## Nuisance configurations

| Setting | Activation probability $p$ | Noise covariance $\Sigma_\epsilon$ |
|---|---:|---|
| Baseline | 0.30 | $0.5I$ |
| Lower activation (`low_p`) | 0.15 | $0.5I$ |
| Higher noise (`high_noise`) | 0.30 | $I$ |
| Correlated noise (`correlated`) | 0.30 | $\begin{pmatrix}0.5&0.2\\0.2&0.5\end{pmatrix}$ |

The [shared numerical configuration](../configs/protocol.json) fixes $n=2$, unit gains, $m=2,3,4,5$, the four settings above, and the fixed-perturbation grid and tolerances. The file preserves the original unused `profile` and `seed` fields. All reported comparisons are deterministic. A separate unit test uses seed 12 for small matching problems. The [controlled-separation implementation](../src/separation_adaptive_dictionary_calibration/separation_study.py) specifies its own scales, fractions, meshes and OLS window.

## Fixed perturbations

Define $h_j=-1+2(j-1)/(m-1)$ for $j=1,\ldots,m$ and $q(z)=\prod_j(z-h_j)$. Let $h(\eta)$ be the sorted real roots of $q+\eta$. The perturbations $\eta_m$ are 0.25, 0.12, 0.06 and 0.025 in order of increasing $m$. Each angle $a$ corresponds to a column $(\cos a,\sin a)^\top$. The two dictionaries in each comparison have the following angles, with $\zeta_j=(j-1)\pi/m$.

| Path | Reference | Alternative |
|---|---|---|
| Separated | $\zeta$ | $\zeta+s e_1$ |
| Near split | $0.035h$ | $(0.035+s)h$ |
| Exact split | $0$ | $sh$ |
| Matched pair | $sh$ | $s h(\eta_m)$ |

The grid $s=0.025,0.04,0.063,0.10,0.16,0.25,0.40$ gives 448 population comparisons across paths, sizes and nuisance settings. The 112 matched pairs also enter the full-law calculations. OLS slopes use only the first four scales. The Section 6 full grid takes $M=2m(m+1)+1$, $t_i=i/(M+1)$, normalized directions $(1,t_i)^\top$, and radii $\sqrt{0.8\ell}$ for $1\leq\ell\leq 2^{m+1}-1$. It contains 91, 375, 1271 or 3843 features. The smaller measured subset from Section 3 uses $Q=4m+1$ of these nodes at $n=2$. Its counts are 63, 195, 527 and 1323. Taking a supremum over a subset can change the numerical discrepancy, so every plotted feature comparison retains the full grid.

## Population computations

For each direction–frequency pair, the population cosine expectation

$$
b_\omega(\vartheta)=\exp(-\omega^\top\Sigma_\epsilon\omega/2)\prod_{j=1}^m[1-p+p\exp(- (\omega^\top d_j)^2/2)]
$$

is evaluated in IEEE 754 `binary64` arithmetic and cross-checked against the explicit $2^m$-term subset expansion. The bottleneck distance $\rho_X$ is computed via thresholded perfect matching, verified against exhaustive permutation search at small dictionary sizes. Across the entire population panel, the product and subset-sum evaluations agree to within $4.45\times10^{-16}$.

For the moment-matched paths, the unperturbed and perturbed polynomial roots are computed at 80-digit decimal precision, achieving maximum polynomial residuals below $1.6\times10^{-81}$ and maximum discrepancies of the matched power sums through degree $m-1$ below $6.4\times10^{-81}$. On each matched pair, the feature attaining the largest discrepancy in `binary64` is reevaluated at 80-digit precision. The acceptance protocol requires $\delta_b>3\times10^{-14}$ and, for the matched pairs, relative agreement within 0.005 between the two precision levels on the selected feature discrepancy. The largest relative discrepancy among these selected-feature comparisons is $1.14\times10^{-6}$.

Implementation lives in [`src/model.py`](../src/separation_adaptive_dictionary_calibration/model.py), [`src/population.py`](../src/separation_adaptive_dictionary_calibration/population.py). Recorded results are in [`results/roots.csv`](../artifacts/canonical_paper_export/results/roots.csv), [`results/population.csv`](../artifacts/canonical_paper_export/results/population.csv), [`results/population_fits.csv`](../artifacts/canonical_paper_export/results/population_fits.csv).

## Pearson divergence checks

The [article checks](../scripts/verify_article.py) reconstruct the 112 fixed-perturbation pairs and all 297 fixed-distance pairs. The verifier enumerates permutations, relabels the second dictionary by an optimal bottleneck assignment and constructs both covariances for every shared activation pattern. The resulting 6,288 matched pairs satisfy $2C'_A-C_A\succ0$ and $2C_A-C'_A\succ0$ numerically. The largest $m\rho_X$ values in the two studies are 0.299390 and 0.0748685, respectively. The smallest noise eigenvalue among the four settings is 0.30.

For each activation pattern $A$, the optimal relabeling preserves the mixture law and gives

$$
\|C_A-C'_A\|_{\mathrm{op}}\leq \|C_A-C'_A\|_F
\leq m\rho_X<0.30\leq\lambda_{\min}(\Sigma_\epsilon).
$$

Since $C'_A\succeq\Sigma_\epsilon$, we have $C_A\prec 2C'_A$, or equivalently $2C_A^{-1}-(C'_A)^{-1}\succ0$. Thus the Gaussian component densities satisfy $\int \phi_A^2/\phi'_A<\infty$. Cauchy–Schwarz with the common mixture weights gives the same conclusion for the mixtures. Interchanging the two dictionaries proves finiteness in the reverse direction.

The footnote in Section 6.2 summarizes the [fixed-perturbation checks](#raw-law-quadrature) and the [fixed-distance checks](#mesh-and-arithmetic-checks). Relative differences in the computed Pearson divergences were below $10^{-6}$ under grid refinement and below $10^{-8}$ in selected comparisons with 60-digit arithmetic on the same grid. These comparisons assess numerical stability without bounding the quadrature error.

## Raw-law quadrature

To evaluate divergences between the complete observation laws in $\mathbb R^2$, we apply the common whitening transformation $W^{-1/2}$ with $W=\Sigma_\epsilon+me_1e_1^\top$. Each of the $2^m$ active subsets contributes its conditional Gaussian density and mixture weight, and the complete mixture densities are accumulated via `log-sum-exp`. Writing $u=\log(f/g)$, the forward Pearson integrand is evaluated as $g\,\operatorname{expm1}(u)^2$ (with $f$ and $g$ exchanged for the reverse divergence), the squared Hellinger distance as $\frac12\int(\sqrt f-\sqrt g)^2$, and the KL divergence via the nonnegative centered kernel $g(e^u u-\operatorname{expm1}(u))$ — which removes the zero-integral linear term and uses a Taylor expansion for small $|u|$.

Integration is performed over $[-R_{\rm box},R_{\rm box}]^2$ using a tensor trapezoidal rule with target spacing $\delta$ and $M_{\rm grid}=\operatorname{round}(2R_{\rm box}/\delta)$ subintervals per axis across the following four grids.

| $R_{\rm box}$ | Target spacing $\delta$ |
|---:|---:|
| 8 | 0.25 |
| 10 | 0.25 |
| 10 | 0.16 |
| 12 | 0.125 |

The finest grid (12, 0.125) supplies all reported divergence values, while the first three grids serve as refinement and domain-size checks (comparing (8, 0.25) against (10, 0.25) isolates sensitivity to box extent at fixed spacing).

The acceptance protocol requires a relative discrepancy below 0.015 across grids and a finest-grid total mass error below $10^{-9}$. In addition, at $s=0.04$ in each baseline model ($m=2,3,4,5$), an independent 60-digit decimal calculation on the $81\times81$ mesh $(R_{\rm box},\delta)=(10,0.25)$ cross-checks the `binary64` evaluations across all five divergence quantities within a relative tolerance of 0.005.

All 112 matched-pair evaluations pass the mesh, domain-size, and mass checks. The 20 selected high-precision comparisons also pass.

| Diagnostic | Observed maximum |
|---|---:|
| Relative mesh discrepancy | $9.397\times10^{-7}$ |
| Relative equal-spacing box discrepancy | $9.416\times10^{-7}$ |
| Finest-grid mass error | below $4.45\times10^{-16}$ |
| Relative discrepancy in high-precision comparisons | $9.575\times10^{-9}$ |

Implementation lives in [`src/raw.py`](../src/separation_adaptive_dictionary_calibration/raw.py). Recorded results are in [`results/raw.csv`](../artifacts/canonical_paper_export/results/raw.csv), [`results/raw_mesh.csv`](../artifacts/canonical_paper_export/results/raw_mesh.csv), [`results/raw_mp.csv`](../artifacts/canonical_paper_export/results/raw_mp.csv).

## Tail diagnostic

To assess truncation error outside $[-R_{\rm box},R_{\rm box}]^2$, an analytic tail envelope was evaluated in floating point after locking the experimental panel. Write $f=\sum_i w_i\phi_{A_i}$ and let $v\phi_B$ ($v>0$) be the all-active component of $g$. Using $g\geq v\phi_B$ and Jensen's inequality for the mixture weights $\sum_i w_i=1$ gives

$$
\frac{(f-g)^2}{g}\leq \frac{f^2}{g}+g\leq \sum_i\frac{w_i}{v}\frac{\phi_{A_i}^2}{\phi_B}+g.
$$

Whenever $H_i=2A_i^{-1}-B^{-1}\succ0$, the ratio $\phi_{A_i}^2/\phi_B$ is proportional to a Gaussian density with covariance $H_i^{-1}$ and total integral $\sqrt{\det B/\det H_i}/\det A_i$, whose mass outside $[-R_{\rm box},R_{\rm box}]^2$ is bounded via a union bound over its two univariate Gaussian marginals. At $R_{\rm box}=12$, the smallest eigenvalue of $H_i$ across all components and both directions is 0.55355, and the largest ratio of the tail envelope to the measured divergence is $4.817\times10^{-11}$. Together with the mesh-refinement checks, these floating-point diagnostics support numerical stability. Rigorous integration-error bounds would be needed to certify the numerical resolution diagnostics.

Implementation lives in [`src/tail_audit.py`](../src/separation_adaptive_dictionary_calibration/tail_audit.py). Recorded results are in [`results/raw_tail_audit.csv`](../artifacts/canonical_paper_export/results/raw_tail_audit.csv).

## Additional nuisance results

The forward Pearson divergence $\chi^2(P_{s,0},P_{s,\eta_m})$ has the following fitted log–log slopes versus $s$ over the four small scales $s\leq0.1$.

| $m$ | Baseline | Lower activation | Higher noise | Correlated noise |
|---:|---:|---:|---:|---:|
| 2 | 3.950 | 3.941 | 3.976 | 3.940 |
| 3 | 5.938 | 5.930 | 5.973 | 5.926 |
| 4 | 7.934 | 7.927 | 7.970 | 7.926 |
| 5 | 9.909 | 9.915 | 9.961 | 9.900 |

Complete tables of directed divergences, normalization checks, grid refinements, and diagnostics are archived in [`results/`](../artifacts/canonical_paper_export/results/). The slope values above are from [`results/raw_fits.csv`](../artifacts/canonical_paper_export/results/raw_fits.csv).

The additional equal-resolution sample scales are obtained by piecewise linear interpolation of $\log N_{0.45}$ against $\log\rho_X$ within the evaluated scale range for each $m$, and the resolution curves are evaluated using the forward Pearson divergence along each of the seven matched pairs. See [`results/equal_resolution.csv`](../artifacts/canonical_paper_export/results/equal_resolution.csv), [`results/resolution.csv`](../artifacts/canonical_paper_export/results/resolution.csv), and [`src/figures.py`](../src/separation_adaptive_dictionary_calibration/figures.py).

### Additional resolution plot and equal-SNR comparison

The two-panel [resolution diagnostic](../artifacts/canonical_paper_export/figures/resolution.pdf) is an additional output. The left panel shows $N_{0.45}$ versus $\rho_X$. The right panel shows the pointwise maximum of the numerical two-point lower-bound diagnostics over the seven evaluated matched pairs at each $m$ (positive values shown). The label “Recovery distance” denotes $\rho_X$, the distance between the dictionaries. Throughout the paper $\Delta_X$ describes separation within one dictionary. The curves provide numerical diagnostics. Their values cannot certify a bound or guarantee a sufficient sample size.

For unit-gain dictionaries, define $\mathrm{SNR}=pm/\operatorname{tr}\Sigma_\epsilon$. For the same matched pair at $m=5$ and $s=0.1$, the settings $(p,\Sigma_\epsilon)=(0.15,0.5I)$ and $(0.30,I)$ both have $\mathrm{SNR}=0.75$, but their numerical scales $N_{0.45}$ are approximately $2.90\times10^{11}$ and $5.81\times10^{12}$, respectively. This is a pair-specific illustration that equal SNR does not imply equal statistical distinguishability. It does not isolate the effects of activation and covariance separately.

## Controlled variation of separation and recovery distance

The reference and perturbed dictionaries use angles $sh$ and $s h(\eta)$, respectively. For each $s$, the code solves for a positive $\eta$ that achieves the target bottleneck distance, via Brent's method on $[0,\eta_m(1+10^{-9})]$. The small expansion of the upper endpoint allows for roundoff. The implementation checks real, simple roots, the nearest-atom assignments in both directions, the achieved distance and the residual of the first $m-1$ power sums of the unscaled roots. Multiplying the roots by $s$ preserves every exactly matched power sum.

### Factorial study

Set $\rho_{0,m}$ to the distance for $s=0.06$ and $\eta=\eta_m/2$. Use each fraction $1/4,1/2,1$ of this distance at each of the six scales $s=0.06,0.08,0.10,0.13,0.16,0.20$. The four sizes and four nuisance settings yield 288 pairs. Each local regression uses 12 observations per size and setting, namely the first four scales and all three distances. Fit

$$
\log \chi^2(P_{s,0},P_{s,\eta})=a+\beta_\rho\log\rho_X+\beta_\Delta\log\Delta_X(D_{s,0})
$$

by least squares. Table 4 uses the reference powers 2 and $2(m-1)$ from the joint information bound (`eq:sep-information`) in Section 5.5.
The two-sided order bound allows scale-dependent factors, so it does not
specify the regression coefficients on a finite grid. The regenerated CSV
uses `rho_reference` and `delta_reference` in place of the old
`rho_predicted` and `delta_predicted` headers. The [16 fitted rows](../artifacts/canonical_paper_export/results/separation_fits.csv) include the reverse-direction fit and the exponents in the alternate coordinates $\log\eta$ and $\log s$. The verification routine reconstructs the pair geometry by exhaustive permutation matching and recomputes all six slopes per row.

### Wide sweep

Use $m=5$ and the baseline nuisance parameters. Fix the recovery distance to its value at $s=0.1$ and $\eta=0.025$. The nine scales are $0.1,0.15,0.2,0.3,0.4,0.6,0.8,1,2\pi/5$. The abscissa of the second panel is the smaller of the two internal separations. Some of these pairs lie outside the local asymptotic regime. The [297 pairs](../artifacts/canonical_paper_export/results/separation_study.csv) include both this sweep and the factorial study.

At confidence level 0.95 the two-point lower bound with exact divergence gives expected diameter at least $0.45\rho_X$ for $N\le 0.405/\chi^2(P,P')$. The plotted `N45` substitutes quadrature for the divergence. It estimates a necessary scale for this pair. It cannot guarantee recovery or coverage at a fixed sample size. Neither study fits an estimator or constructs a confidence region.

### Mesh and arithmetic checks

Each comparison uses all $2^m$ centered Gaussian components. The tensor trapezoidal grids are given as pairs of box half-width and target spacing. In each case the last grid supplies the reported divergence.

| Study | First grid | Second grid | Final grid | Independent same-mesh arithmetic check |
|---|---|---|---|---|
| Factorial | $(10,0.20)$ | $(12,0.20)$ | $(12,0.125)$ | $(10,0.20)$ |
| Wide | $(16,0.16)$ | $(20,0.16)$ | $(20,0.125)$ | $(16,0.25)$ |

For each directed Pearson divergence the relative difference between either earlier grid and the final grid must be below $10^{-4}$. Final-grid mass errors must be below $10^{-8}$, relative target-distance errors below $10^{-10}$ and power-sum residuals below $10^{-11}$. Both divergences must be positive. All rows passed. The largest mesh discrepancy in the archived panel was $1.145\times10^{-8}$, the largest relative target error $4.02\times10^{-14}$, and the largest moment residual $1.377\times10^{-14}$.

The [independent calculation](../src/separation_adaptive_dictionary_calibration/separation_precision.py) uses 60 decimal digits for roots, covariance construction, whitening, and density evaluation. It selects the smallest forward divergence within each of five size–setting combinations, namely $(2,\mathrm{baseline})$, $(3,\mathrm{correlated})$, $(4,\mathrm{baseline})$, $(5,\mathrm{high\ noise})$, $(5,\mathrm{baseline})$, plus the largest scale of the wide sweep. Across the [six records](../artifacts/canonical_paper_export/results/separation_precision.csv), the maximum relative difference between double and multiprecision arithmetic for the forward or reverse Pearson divergence was $1.159\times10^{-9}$. These comparisons assess arithmetic on a common mesh. The continuous integration error remains uncertified.

## Recalculation tolerances

The `--recompute` command checks matching row identifiers and compares selected positive quantities to the archive with zero absolute tolerance. A relative tolerance of $10^{-4}$ applies to fixed-path feature discrepancies, distances and their fitted slopes. A tolerance of $10^{-5}$ applies to fixed-path divergences and `N45`, the directed Pearson slopes, and controlled-study distances, internal separations, directed Pearson divergences, `N45` and the four fitted geometry exponents. These are software regression tolerances. They do not modify the acceptance rules of the experiments above.

A Linux rerun with Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, Matplotlib 3.10.8 and mpmath 1.3.0 agreed with the archived controlled-separation study, fit and precision files in every CSV field. For the fixed paths the maximum relative differences were below $1.17\times10^{-6}$ for the cosine discrepancies and $4.0\times10^{-8}$ for either directed Pearson divergence. Both displayed slope tables agreed to all three decimal places.
