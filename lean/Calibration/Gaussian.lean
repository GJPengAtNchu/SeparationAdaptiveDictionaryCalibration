import Calibration.Spectral
import Calibration.Factor
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian density for positive definite covariance

The Gaussian normalization, integrability and characteristic function
are derived by a linear change of variables and the isotropic Gaussian
integral. The frequency convention in charFun uses radians.
-/

noncomputable section
namespace Calibration.Gaussian
open MeasureTheory Calibration.Spectral
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_const (n : ℕ) :
    ((Real.pi : ℂ) / (1/2)) ^ ((n : ℂ)/2) =
      (Real.sqrt ((2 * Real.pi)^n) : ℂ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity),
    Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 1 <;> ring

/-- Fourier integral before introducing any change of coordinates. -/
theorem isotropic (t : E) :
    (∫ z, (Real.exp (-‖z‖^2/2) : ℂ) * Complex.exp (↑⟪z,t⟫ * Complex.I)) =
    (Real.sqrt ((2 * Real.pi) ^ Module.finrank ℝ E) : ℂ) *
      (Real.exp (-‖t‖^2/2) : ℂ) := by
  have hi := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (b := (1/2 : ℂ)) (by norm_num) Complex.I t
  rw [norm_const, Complex.I_sq] at hi
  calc
    _ = ∫ z : E, Complex.exp (-(1 / 2) * (‖z‖ : ℂ)^2 + Complex.I * ↑⟪t,z⟫) := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      simp only [Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm t z]
      congr 1
      push_cast
      ring
    _ = _ := by
      rw [hi, Complex.ofReal_exp]
      congr 2
      push_cast
      ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem det_ne (T : E ≃L[ℝ] E) : T.toContinuousLinearMap.det ≠ 0 := by
  change LinearMap.det (T.toLinearEquiv : E →ₗ[ℝ] E) ≠ 0
  rw [← LinearEquiv.coe_det]
  exact Units.ne_zero _

/-- The absolute determinant appears because the integral is over the
original variable, and the new variable is mapped forward by T. -/
theorem change_variable (T : E ≃L[ℝ] E) (f : E → ℂ) (hf : Continuous f) :
    (∫ y, f y) = (↑|T.toContinuousLinearMap.det| : ℂ) * ∫ z, f (T z) := by
  have hmap : Measure.map T volume = ENNReal.ofReal |T.toContinuousLinearMap.det⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (f := T.toContinuousLinearMap.toLinearMap) (det_ne T)
  rw [← integral_map T.continuous.measurable.aemeasurable hf.aestronglyMeasurable, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul, abs_inv,
    Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (det_ne T))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_density (A : E →L[ℝ] E) : Continuous (gaussian A) := by
  unfold gaussian
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem nonneg (A : E →L[ℝ] E) (z : E) : 0 ≤ gaussian A z := by
  unfold gaussian
  positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussian_comp (A : E →L[ℝ] E) (T : E ≃L[ℝ] E)
    (hinv : ∀ x y, ⟪x,A.inverse y⟫ = ⟪T.symm x,T.symm y⟫)
    (hdet : A.det = T.toContinuousLinearMap.det ^ 2) (z : E) :
    gaussian A (T z) =
      (1 / (Real.sqrt ((2 * Real.pi)^Module.finrank ℝ E) * |T.toContinuousLinearMap.det|))
      * Real.exp (-‖z‖^2/2) := by
  rw [gaussian, hinv, T.symm_apply_apply, real_inner_self_eq_norm_sq, hdet,
    Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

/-- The characteristic integral in arbitrary covariance coordinates. -/
theorem integral_of_factor (A : E →L[ℝ] E) (T : E ≃L[ℝ] E)
    (hq : ∀ x y, ⟪x,A y⟫ = ⟪T x,T y⟫)
    (hinv : ∀ x y, ⟪x,A.inverse y⟫ = ⟪T.symm x,T.symm y⟫)
    (hdet : A.det = T.toContinuousLinearMap.det ^ 2)
    (hs : ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫) (t : E) :
    (∫ z, (gaussian A z : ℂ) * Complex.exp (↑⟪z,t⟫ * Complex.I)) =
      (Real.exp (-(1/2) * ⟪t,A t⟫) : ℂ) := by
  have hc := continuous_density A
  let f : E → ℂ := fun z => ↑(gaussian A z) * Complex.exp (↑⟪z,t⟫ * Complex.I)
  have hf : Continuous f := by unfold f; fun_prop
  let K := Real.sqrt ((2 * Real.pi)^Module.finrank ℝ E)
  let D := |T.toContinuousLinearMap.det|
  have hi : (∫ z, f (T z)) =
      (↑(1 / (K * D)) : ℂ) * ((K : ℂ) * (Real.exp (-‖T t‖^2/2) : ℂ)) := by
    rw [show (K : ℂ) * (Real.exp (-‖T t‖^2/2) : ℂ) = _ from (isotropic (T t)).symm,
      ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      simp only [f, gaussian_comp A T hinv hdet, hs, Complex.ofReal_mul, mul_assoc, K, D]
  change (∫ z, f z) = _
  rw [change_variable T f hf, hi, hq, real_inner_self_eq_norm_sq,
    show -(1/2) * ‖T t‖^2 = -‖T t‖^2/2 by ring]
  have hK : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold K; positivity)
  have hD : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (det_ne T))
  change (D : ℂ) * _ = _
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one]
  field_simp
  ring

/-- The value at zero gives integrability and unit mass. -/
theorem normalized (A : E →L[ℝ] E)
    (hi : ∀ t, (∫ z, (gaussian A z : ℂ) * Complex.exp (↑⟪z,t⟫ * Complex.I)) =
      (Real.exp (-(1/2) * ⟪t,A t⟫) : ℂ)) :
    Integrable (gaussian A) ∧ (∫ z, gaussian A z) = 1 := by
  have hz : (∫ z, (gaussian A z : ℂ)) = 1 := by simpa using hi 0
  have hi' : Integrable (fun z => (gaussian A z : ℂ)) := by
    by_contra h
    exact one_ne_zero (hz.symm.trans (integral_undef h))
  have hreal : Integrable (gaussian A) := hi'.re
  exact ⟨hreal, Complex.ofReal_injective (by rw [Complex.ofReal_one, ← hz, integral_complex_ofReal])⟩

/-- Re-express the complex integral as the characteristic function of
the measure with this density. -/
theorem char_integral (A : E →L[ℝ] E) (t : E) :
    charFun (volume.withDensity (fun z => ENNReal.ofReal (gaussian A z))) t =
      (∫ z, (gaussian A z : ℂ) * Complex.exp (↑⟪z,t⟫ * Complex.I)) := by
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (continuous_density A).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (nonneg A _), Complex.real_smul]


/-- Characteristic function of a positive definite Gaussian density on
a finite-dimensional real inner product space. -/
theorem char (A : E →L[ℝ] E) (hs : ∀ x y, ⟪x,A y⟫ = ⟪y,A x⟫)
    (hp : ∀ x, x ≠ 0 → 0 < ⟪x,A x⟫) :
    Continuous (gaussian A) ∧ (∀ z, 0 ≤ gaussian A z) ∧ Integrable (gaussian A) ∧
    ∀ t, charFun (volume.withDensity (fun z => ENNReal.ofReal (gaussian A z))) t =
      (Real.exp (-(1/2) * ⟪t,A t⟫) : ℂ) := by
  obtain ⟨T,hq,hinv,hdet,hsym⟩ := Factor.square A hs hp
  have hi := integral_of_factor A T hq hinv hdet hsym
  exact ⟨continuous_density A, nonneg A, (normalized A hi).1,
    fun t => (char_integral A t).trans (hi t)⟩

end Calibration.Gaussian
