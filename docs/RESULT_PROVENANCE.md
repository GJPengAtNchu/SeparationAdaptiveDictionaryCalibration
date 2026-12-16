# Result provenance

Section 6 data come from the [canonical results](../artifacts/canonical_paper_export/results/).
Each CSV uses a header and one record per row. The figures are archived in
[PDF and PNG](../artifacts/canonical_paper_export/figures/). Use the source labels
below to match different manuscript layouts.

| Paper label or diagnostic | CSV inputs | Number of records | Replay output |
|---|---|---:|---|
| Path definitions, `tab:paths` | roots | 4 | Defined by the [design](NUMERICAL_PROTOCOL.md) and model code |
| `fig:population` | population | 448 | population.pdf |
| `tab:popslopes` | population_fits, raw_fits | 64, 16 | population_slopes.csv |
| `fig:raw`, fixed matched-pair divergences | raw, raw_mesh, raw_mp, raw_tail_audit | 112, 448, 20, 224 | raw_scaling.pdf and input checks |
| `tab:sep-fits` | separation_study, separation_fits | 297, 16 | separation_slopes.csv |
| `fig:sep-study` | separation_study | 288 factorial + 9 wide | separation_scaling.pdf |
| Same-mesh precision comparisons | separation_precision | 6 | Checked in both Pearson directions |
| Additional resolution diagnostics | equal_resolution, resolution | 48, 2,000 | resolution.pdf |

The three manuscript figures are `population`, `raw_scaling` and
`separation_scaling`, in order. Only `resolution` is supplemental.
Each PDF has a corresponding PNG.
The slope tables use baseline values to three decimals. The local OLS fit in the
controlled study uses 12 rows for each pair of source count and nuisance setting.
The reported 16 fits exclude the nine wide rows.

## Reading the sample threshold

At five sources the wide sweep holds the bottleneck distance near 0.0149737.
The endpoint separations are about 0.0447 and 0.8109. Forward divergences near
1.176 × 10⁻¹² and 5.324 × 10⁻⁶ yield thresholds near 3.44 × 10¹¹ and 7.61 × 10⁴.
All three quantities are pair-specific. The threshold uses forward Pearson divergence
and 95% coverage. It is distinct from the asymptotic minimax rate over a class.

## Integrity

The numerical exports retain the original CSV and figure bytes. Source files were
organized as a package with relative imports, separate output paths and command-line
checks. The [manifest](../MANIFEST.sha256) protects the archived snapshot. Fresh
runs are compared by numerical tolerances because floating-point implementations
and plotting dependencies differ by platform.
