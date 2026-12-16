# Reproducibility scope

The archived data and executable studies cover the population experiments in Section 6.
They do not simulate the coverage of the ideal confidence correspondence or implement
its continuous nonconvex feasibility problem.

| Command from the repository root | What it checks |
|---|---|
| `python scripts/validate_release.py` | SHA-256, file list, local Markdown links, proof-source inventory, tests and replay |
| `python scripts/reproduce.py` | Reconstructs geometry and OLS diagnostics from the archived data, renders three paper figures, one extra diagnostic and two fitted tables |
| `python scripts/reproduce.py --recompute` | Recomputes all 13 CSVs and reruns both verifiers, compares principal quantities and renders fresh figures and tables |
| `python scripts/check_lean.py` | Checks the Lean project and transitive theorem dependencies separately |
| `python scripts/validate_release.py --full --lean` | Runs all of the above |

The grid tests check the relationship between the $Q$ measured nodes of
Section 3 and the full $M$-node grid of Section 6. The two numerical verifiers
check the four reported sensitivities, all 32 directed Pearson slopes, 48
fixed-distance sweeps, both fitted exponent ranges and the reported wide-sweep
endpoints. The number $0.405/\chi^2$ is a necessary threshold for a pair.
The class-wide comparison of least sample sizes is proved separately in
[Gain.ratio](../lean/Calibration/Gain.lean).

The full computation tests the deterministic design, including every retained case.
It does not certify the error of numerical integration over the plane. The precision
checks use the same finite grids and rounded model inputs as specified in the
[protocol](NUMERICAL_PROTOCOL.md). Output bytes can vary with numerical libraries,
fonts, PDF metadata and operating system.

The canonical exports are read-only inputs to the public commands. Inspection of
numerical discrepancies should precede any intentional change to these files. To
refresh the manifest after a reviewed source change, use
`python scripts/build_manifest.py --write`, then repeat validation and inspect
the manifest diff. The manifest excludes its own bytes and local build outputs.
