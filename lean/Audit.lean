import Calibration
import Lean.Util.CollectAxioms

/-! Inspect the checked environment, including private helpers in every imported
Calibration module. Fail closed on dependencies outside Lean's standard logical base. -/
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut statements := 0
  for (n, info) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    unless (`Calibration).isPrefixOf env.header.moduleNames[i.toNat]! do continue
    if let .thmInfo _ := info then
      roots := roots.push n
      if !n.isInternal && !isPrivateName n then statements := statements + 1
  -- Keep the paper-facing statements and their concrete instantiations in scope.
  let required : Array Name := #[
    `Calibration.Moments.isolated_minimum,
    `Calibration.Moments.activation_bound,
    `Calibration.Variance.activation_from_radial,
    `Calibration.Bank.for_target,
    `Calibration.Minimax.sharp_rates_uniform,
    `Calibration.Guarantees.uniform_for_target,
    `Calibration.Guarantees.uniform_all_four,
    `Calibration.Full.sharp_uniform,
    `Calibration.Concrete.sharp_uniform,
    `Calibration.Cancellation.reversed_mixed_bound,
    `Calibration.Upper.mean_error,
    `Calibration.Concrete.weighted,
    `Calibration.Concrete.noise_exists,
    `Calibration.Concrete.product,
    `Calibration.Concrete.Class.compact,
    `Calibration.Concrete.Class.inhabited,
    `Calibration.Concrete.Class.unrestricted,
    `Calibration.Concrete.Class.noise,
    `Calibration.Concrete.upper,
    `Calibration.Concrete.sharp,
    `Calibration.FiniteRatio.precision_pd,
    `Calibration.FiniteRatio.comparison_iff,
    `Calibration.FiniteRatio.ratio_integrable,
    `Calibration.FiniteRatio.mixture_integrable,
    `Calibration.FiniteRatio.matched_frobenius,
    `Calibration.FiniteRatio.compare,
    `Calibration.FiniteRatio.reindex,
    `Calibration.FiniteRatio.both,
    `Calibration.FiniteRatio.study_floor,
    `Calibration.FiniteRatio.study,
    `Calibration.FiniteRatio.div_pos,
    `Calibration.FiniteRatio.study_positive,
    `Calibration.Empirical.cross_eq,
    `Calibration.Empirical.recover,
    `Calibration.Empirical.formula,
    `Calibration.Empirical.features,
    `Calibration.BlindCovariance.dim_two,
    `Calibration.BlindCovariance.mixed,
    `Calibration.BlindCovariance.psd,
    `Calibration.BlindCovariance.invisible,
    `Calibration.BlindCovariance.distinguish,
    `Calibration.Restricted.fill_spec,
    `Calibration.Restricted.replace,
    `Calibration.Restricted.region_eq,
    `Calibration.Restricted.known,
    `Calibration.Splitting.differential,
    `Calibration.Splitting.shift,
    `Calibration.Splitting.separation,
    `Calibration.Splitting.even_quadratic,
    `Calibration.Splitting.vibration,
    `Calibration.Splitting.first_power,
    `Calibration.Splitting.exact_split,
    `Calibration.Splitting.near_split,
    `Calibration.Splitting.population,
    `Calibration.Splitting.characteristic,
    `Calibration.Splitting.law_swap,
    `Calibration.Certification.attained,
    `Calibration.Certification.false_certificate,
    `Calibration.Certification.measurable_certificate,
    `Calibration.Certification.fixed_sample,
    `Calibration.Hankel.projected_noise,
    `Calibration.Hankel.measured_iff,
    `Calibration.Cumulants.choice_one,
    `Calibration.Cumulants.choice_bounds,
    `Calibration.Cumulants.uniform_choice,
    `Calibration.Curve.degree_difference,
    `Calibration.Curve.transfer,
    `Calibration.Bank.fits,
    `Calibration.Bank.cardinality,
    `Calibration.Bank.transport,
    `Calibration.Bank.all_four,
    `Calibration.Paper.nodes_subset,
    `Calibration.Measured.inverse,
    `Calibration.Measured.comparison,
    `Calibration.Gain.work_ratio,
    `Calibration.Gain.ratio,
    `Calibration.Hankel.measured_span,
    `Calibration.Hankel.rows_invisible,
    `Calibration.Hankel.symmetric_blind,
    `Calibration.Paper.upper, `Calibration.Full.sharp,
    `Calibration.Intervals.pair_support, `Calibration.Moments.lemma_min,
    `Calibration.Matching.power_inverse, `Calibration.Matching.separated_inverse,
    `Calibration.Unrestricted.upper, `Calibration.Unrestricted.sharp,
    `Calibration.Application.design, `Calibration.Application.both,
    `Calibration.Examples.two, `Calibration.Examples.three,
    `Calibration.Examples.four, `Calibration.Examples.five,
    `Calibration.Corollary.sharpchi, `Calibration.Corollary.uniform,
    `Calibration.Corollary.fixed, `Calibration.Pearson.eq,
    `Calibration.BothBanks.direct_inverse, `Calibration.BothBanks.tensor_inverse,
    `Calibration.PairBound.pairbound, `Calibration.PairBound.necessary,
    `Calibration.Optimality.sharp, `Calibration.Optimality.holder,
    `Calibration.Hankel.direct_span, `Calibration.Hankel.invisible,
    `Calibration.Covariance.centered_identity, `Calibration.Covariance.identification]
  for name in required do
    unless roots.contains name do
      throwError "Expected a checked project theorem named {name}"
  logInfo m!"Found {required.size} required proof entry points."
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for a in result.axioms do
    unless allowed.contains a do throwError "Unapproved axiom {a}"
  logInfo m!"Checked {statements} public theorem declarations. Axiom union {result.axioms}"
