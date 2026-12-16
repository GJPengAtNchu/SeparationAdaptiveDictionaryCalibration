# Methods and code

All modules below are in the [Python package](../src/separation_adaptive_dictionary_calibration/).
The numerical code evaluates the population experiment. The formal development has a
[separate map](PROOF_MAP.md).

| Paper operation | Source | What to inspect |
|---|---|---|
| Fixed geometry, gains and nuisance settings | [protocol.json](../configs/protocol.json), [model.py](../src/separation_adaptive_dictionary_calibration/model.py) | Angular roots, precision, direct bank and projected distances |
| Signed factor comparison | [model.py](../src/separation_adaptive_dictionary_calibration/model.py) | Unit-gain chordal costs and threshold perfect matching |
| Population feature discrepancy | [population.py](../src/separation_adaptive_dictionary_calibration/population.py) | Product formula, subset expansion and a selected high-precision peak |
| Mixture divergences | [raw.py](../src/separation_adaptive_dictionary_calibration/raw.py) | Common whitening, four fixed-perturbation meshes, both Pearson directions, KL and Hellinger |
| Finite box diagnostics | [tail_audit.py](../src/separation_adaptive_dictionary_calibration/tail_audit.py) | Gaussian tail calculation for the fixed-perturbation study |
| Independent variation | [separation_study.py](../src/separation_adaptive_dictionary_calibration/separation_study.py) | Target-distance root solving, local and wide mesh grids and two-variable regressions |
| Independent precision calculation | [separation_precision.py](../src/separation_adaptive_dictionary_calibration/separation_precision.py) | Six selected comparisons using 60 decimal digits |
| Figures | [figures.py](../src/separation_adaptive_dictionary_calibration/figures.py), [separation_figures.py](../src/separation_adaptive_dictionary_calibration/separation_figures.py) | Plot input selection and rendering |
| Tables and recomputation | [reproduce.py](../scripts/reproduce.py) | Numerical panel generation, manuscript rounding and comparison to archived data |
| Independent checks | [fixed panel](../scripts/verify_tables.py), [controlled panel](../scripts/verify_separation.py), [tests](../tests/) | Row design, identities, regressions, tolerances and selected fresh quadratures |

The two-dimensional experiment deliberately uses the **direct** bank for every
comparison. Its frequency counts are 91, 375, 1,271 and 3,843 for two through
five sources. The smaller tensor bank in Appendix A is a separate theoretical construction.
