import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hoeffding's lemma for the cosine observations in Section 4

For a measurable X taking values in [-1,1], the second derivative of its
log moment generating function is bounded above by one. Its tangent at zero
then gives the exact unit sub-Gaussian variance proxy after centering.
-/

noncomputable section
namespace Calibration.Bounded
open Set MeasureTheory ProbabilityTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : Ω → ℝ) (hX : Measurable X) (hb : ∀ ω, |X ω| ≤ 1)

include hX hb

theorem integrable_exp (v : ℝ) :
    Integrable (fun ω => exp (v * X ω)) μ := by
  refine Integrable.of_mem_Icc 0 (exp |v|)
    (measurable_exp.comp_aemeasurable (hX.aemeasurable.const_mul v)) ?_
  apply ae_of_all
  intro ω
  refine ⟨(exp_pos _).le, exp_le_exp.mpr ?_⟩
  calc
    _ ≤ |v * X ω| := le_abs_self _
    _ = |v| * |X ω| := abs_mul _ _
    _ ≤ |v| * 1 := mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg _)
    _ = |v| := mul_one _

theorem interior_exp (v : ℝ) : v ∈ interior (integrableExpSet X μ) := by
  have h : integrableExpSet X μ = univ :=
    eq_univ_of_forall (fun t => integrable_exp μ X hX hb t)
  rw [h, interior_univ]
  exact mem_univ _

/-- The tilted second moment of a variable in [-1,1] is at most one. -/
theorem cgf_curvature (v : ℝ) : deriv (deriv (cgf X μ)) v ≤ 1 := by
  have h := interior_exp μ X hX hb v
  have hi := integrable_exp μ X hX hb v
  have h2 := iteratedDeriv_two_cgf h
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  rw [h2]
  apply le_trans (sub_le_self _ (sq_nonneg _))
  rw [div_le_iff₀ (mgf_pos hi), one_mul]
  refine integral_mono (integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 2) hi ?_
  intro ω
  exact mul_le_of_le_one_left (exp_pos _).le ((sq_le_one_iff_abs_le_one _).mpr (hb ω))

/-- Supporting line at zero for the log MGF minus the quadratic term. -/
theorem cgf_bound (v : ℝ) :
    cgf X μ v - v^2 / 2 ≤ v * ∫ w, X w ∂μ := by
  let f := fun u : ℝ => cgf X μ u - u^2 / 2
  let g := fun u : ℝ => deriv (cgf X μ) u - u
  have ha (u : ℝ) := analyticAt_cgf (interior_exp μ X hX hb u)
  have hf (u : ℝ) : HasDerivAt f (g u) u := by
    have hq : HasDerivAt (fun x : ℝ => x^2 / 2) u u := by
      convert ((hasDerivAt_id' u).pow 2).div_const (2 : ℝ) using 1
      norm_num
    exact (ha u).differentiableAt.hasDerivAt.sub hq
  have hg (u : ℝ) :
      HasDerivAt g (deriv (deriv (cgf X μ)) u - 1) u :=
    (ha u).deriv.differentiableAt.hasDerivAt.sub (hasDerivAt_id' u)
  have hant : Antitone g := by
    refine antitone_of_deriv_nonpos (fun u => (hg u).differentiableAt) ?_
    intro u
    rw [(hg u).deriv]
    exact sub_nonpos.mpr (cgf_curvature μ X hX hb u)
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = ∫ w, X w ∂μ := by
    simp [g, deriv_cgf_zero (interior_exp μ X hX hb 0)]
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun u => (hf u).continuousAt
  change f v ≤ v * ∫ w, X w ∂μ
  rw [← hg0]
  rcases lt_trichotomy v 0 with hneg | hzero | hpos
  · obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope f g hneg hfc.continuousOn
      (fun w _ => hf w)
    have hh := (le_div_iff₀ (sub_pos.mpr hneg)).mp (hu' ▸ hant hu.2.le : g 0 ≤ _)
    linarith
  · simp [hzero, hf0]
  · obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope f g hpos hfc.continuousOn
      (fun w _ => hf w)
    have hh := (div_le_iff₀ (sub_pos.mpr hpos)).mp (hu' ▸ hant hu.1.le : _ ≤ g 0)
    linarith

/-- The sign agrees with population mean minus empirical observation. -/
theorem centered_subgaussian :
    HasSubgaussianMGF (fun ω => (∫ w, X w ∂μ) - X ω) 1 μ := by
  let b := ∫ w, X w ∂μ
  constructor
  · intro t
    have hi := (integrable_exp μ X hX hb (-t)).const_mul (exp (t * b))
    convert hi using 1
    ext ω
    rw [← exp_add]
    unfold b
    congr 1
    ring
  · intro t
    change mgf (fun ω => b + (-X) ω) μ t ≤ _
    rw [mgf_const_add, mgf_neg, ← exp_cgf (integrable_exp μ X hX hb (-t)),
      ← exp_add, exp_le_exp]
    simp only [NNReal.coe_one, one_mul]
    unfold b
    linarith [cgf_bound μ X hX hb (-t)]

end Calibration.Bounded
