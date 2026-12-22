# Methods and code

All modules below are in the [Python package](../src/separation_adaptive_dictionary_calibration/).
The numerical code evaluates the population experiment. The formal development has a
[separate map](PROOF_MAP.md).

| Paper operation | Source | What to inspect |
|---|---|---|
| Fixed geometry, gains and nuisance settings | [protocol.json](../configs/protocol.json), [model.py](../src/separation_adaptive_dictionary_calibration/model.py) | Angular roots, precision, measured and full grids, projected distances |
| Signed factor comparison | [model.py](../src/separation_adaptive_dictionary_calibration/model.py) | Unit-gain chordal costs and threshold perfect matching |
| Population feature discrepancy | [population.py](../src/separation_adaptive_dictionary_calibration/population.py) | Product formula, subset expansion and a selected high-precision peak |
| Mixture divergences | [raw.py](../src/separation_adaptive_dictionary_calibration/raw.py) | Common whitening, four fixed-perturbation meshes, both Pearson directions, KL and Hellinger |
| Finite box diagnostics | [tail_audit.py](../src/separation_adaptive_dictionary_calibration/tail_audit.py) | Gaussian tail calculation for the fixed-perturbation study |
| Independent variation | [separation_study.py](../src/separation_adaptive_dictionary_calibration/separation_study.py) | Target-distance root solving, local and wide mesh grids and two-variable regressions |
| Independent precision calculation | [separation_precision.py](../src/separation_adaptive_dictionary_calibration/separation_precision.py) | Six selected comparisons using 60 decimal digits |
| Figures 1 and 2 | [illustrations.py](../src/separation_adaptive_dictionary_calibration/illustrations.py) | Normalized branches at $m=3$ and the two dictionaries on each of the four paths |
| Figures 3–5 | [figures.py](../src/separation_adaptive_dictionary_calibration/figures.py), [separation_figures.py](../src/separation_adaptive_dictionary_calibration/separation_figures.py) | Plot input selection and rendering |
| Tables and recomputation | [reproduce.py](../scripts/reproduce.py) | Numerical panel generation, manuscript rounding and comparison to archived data |
| Sections 6.4–6.5 | [verify_article.py](../scripts/verify_article.py) | Bottleneck relabeling, both covariance inequalities, the Figure 5(a) ratios and archived precision bounds |
| Independent checks | [fixed panel](../scripts/verify_tables.py), [controlled panel](../scripts/verify_separation.py), [tests](../tests/) | Row design, identities, regressions, tolerances and selected fresh quadratures |

## Choosing the grid

Use `model.measured_bank(m, n, indices=...)` for the $Q=4m(n-1)+1$
measured directions. It defaults to the first $Q$ nodes, as in `Paper.nodes`.
`model.direction_counts(m, n)` returns $(M,Q)$. The node denominator is
$M+1$ for either selection. The two-dimensional experiments call
`model.bank(m)` to evaluate the full grid of 91, 375, 1,271 or 3,843
frequencies for two through five sources.

[Grid tests](../tests/test_measured_bank.py) check the exact row selection,
the variance moment identity in rational arithmetic and a three-sensor
covariance perturbation missed by every measured direction. The general
bounds are in [Curve](../lean/Calibration/Curve.lean) and
[Visibility](../lean/Calibration/Visibility.lean).
