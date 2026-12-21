import Calibration

/-! Optional reader's guide. Run with lake env lean Inspect.lean.
The displayed types and transitive dependencies come from the checked project. -/

#check Calibration.Paper.upper
#check Calibration.Full.sharp
#check Calibration.Intervals.pair_support
#check Calibration.Moments.lemma_min
#check Calibration.Matching.power_inverse
#check Calibration.Matching.separated_inverse
#check Calibration.Unrestricted.upper
#check Calibration.Unrestricted.sharp
#check Calibration.Corollary.sharpchi
#check Calibration.Application.both
#print Calibration.Corollary.LocalOrders
#print Calibration.Divergence.Sharp
#print Calibration.Divergence.Joint
#print Calibration.Corollary.Fixed
#print Calibration.Corollary.CommonLimit
#print Calibration.Pearson.div
#check Calibration.BothBanks.direct
#check Calibration.BothBanks.tensor
#print axioms Calibration.Paper.upper
#print axioms Calibration.Full.sharp
#print axioms Calibration.Corollary.sharpchi

#print Calibration.Bank.count
#check Calibration.Cumulants.choice_one
#check Calibration.Cumulants.choice_bounds
#check Calibration.Cumulants.uniform_choice
#check Calibration.Curve.degree_difference
#check Calibration.Curve.transfer
#check Calibration.Bank.fits
#check Calibration.Bank.cardinality
#check Calibration.Bank.transport
#check Calibration.Bank.all_four
#check Calibration.Paper.nodes_subset
#check Calibration.Measured.inverse
#check Calibration.Measured.comparison
#check Calibration.Gain.work_ratio
#check Calibration.Gain.ratio
#check Calibration.Hankel.measured_span
#check Calibration.Hankel.rows_invisible
#check Calibration.Hankel.symmetric_blind
#print axioms Calibration.Measured.comparison
#print axioms Calibration.Gain.ratio
#check Calibration.Hankel.projected_noise
#check Calibration.Hankel.measured_iff
#print axioms Calibration.Hankel.measured_iff
#check Calibration.Certification.attained
#check Calibration.Certification.false_certificate
#check Calibration.Certification.measurable_certificate
#check Calibration.Certification.fixed_sample
#print axioms Calibration.Certification.fixed_sample
#check Calibration.Concrete.weighted
#check Calibration.Concrete.noise_exists
#check Calibration.Concrete.product
#check Calibration.Concrete.Class.compact
#check Calibration.Concrete.Class.inhabited
#check Calibration.Concrete.Class.unrestricted
#check Calibration.Concrete.Class.noise
#check Calibration.Concrete.upper
#check Calibration.Concrete.sharp
#check Calibration.FiniteRatio.precision_pd
#check Calibration.FiniteRatio.comparison_iff
#check Calibration.FiniteRatio.ratio_integrable
#check Calibration.FiniteRatio.mixture_integrable
#check Calibration.FiniteRatio.matched_frobenius
#check Calibration.FiniteRatio.compare
#check Calibration.FiniteRatio.reindex
#check Calibration.FiniteRatio.both
#check Calibration.FiniteRatio.study_floor
#check Calibration.FiniteRatio.study
#check Calibration.FiniteRatio.div_pos
#check Calibration.FiniteRatio.study_positive
#check Calibration.Empirical.cross_eq
#check Calibration.Empirical.recover
#check Calibration.Empirical.formula
#check Calibration.Empirical.features
#check Calibration.BlindCovariance.dim_two
#check Calibration.BlindCovariance.mixed
#check Calibration.BlindCovariance.psd
#check Calibration.BlindCovariance.invisible
#check Calibration.BlindCovariance.distinguish
#check Calibration.Restricted.fill_spec
#check Calibration.Restricted.replace
#check Calibration.Restricted.region_eq
#check Calibration.Restricted.known
#check Calibration.Splitting.differential
#check Calibration.Splitting.shift
#check Calibration.Splitting.separation
#check Calibration.Splitting.even_quadratic
#check Calibration.Splitting.vibration
#check Calibration.Splitting.first_power
#check Calibration.Splitting.exact_split
#check Calibration.Splitting.near_split
#check Calibration.Splitting.population
#check Calibration.Splitting.characteristic
#check Calibration.Splitting.law_swap
#print axioms Calibration.Concrete.upper
#print axioms Calibration.Concrete.sharp
#print axioms Calibration.FiniteRatio.study_positive
#print axioms Calibration.BlindCovariance.distinguish
#print axioms Calibration.Restricted.known
#print axioms Calibration.Splitting.vibration
#print axioms Calibration.Splitting.exact_split


/- Manuscript alignment. Expose both the quantified definitions and
the checked results so a reader can inspect their dependency order. -/
#print Calibration.Bank.Holds
#print Calibration.Minimax.RatesAt
#print Calibration.Minimax.UniformRates
#print Calibration.Guarantees.UniformSharp
#print Calibration.Upper.meanConstant
#check Calibration.Moments.isolated_minimum
#check Calibration.Moments.activation_bound
#check Calibration.Variance.activation_from_radial
#check Calibration.Bank.for_target
#check Calibration.Minimax.sharp_rates_uniform
#check Calibration.Guarantees.uniform_for_target
#check Calibration.Guarantees.uniform_all_four
#check Calibration.Full.sharp_uniform
#check Calibration.Concrete.sharp_uniform
#check Calibration.Cancellation.reversed_mixed_bound
#check Calibration.Upper.mean_error
#print axioms Calibration.Concrete.sharp_uniform
#print axioms Calibration.Upper.mean_error
#print axioms Calibration.Bank.for_target
#print axioms Calibration.Variance.activation_from_radial
#print axioms Calibration.Cancellation.reversed_mixed_bound
