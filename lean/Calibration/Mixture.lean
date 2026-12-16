import Calibration.Independent
import Calibration.Spectral
import Calibration.Gaussian

/-!
# Density of a linearly transformed Bernoulli–Gaussian observation

We identify the joint law by scalar projections. This proof handles
coincident subset covariances and uses a single linear change of variables
for all activation subsets. The determinant factor is already included in
the transformed Gaussian densities.
-/
noncomputable section
namespace Calibration.Mixture

open MeasureTheory Independent Directions Spectral
open scoped NNReal RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m n : ℕ}

private theorem char_density (f : E → ℝ) (hf : Continuous f) (h : ∀ z, 0 ≤ f z) (t : E) :
    charFun (volume.withDensity (fun z => ENNReal.ofReal (f z))) t =
      ∫ z, f z • Complex.exp (↑⟪z,t⟫ * Complex.I) := by
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul
    hf.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h _)]

/-- The characteristic function of a finite mixture of nonnegative densities. -/
theorem char_sum [Fintype ι] (w : ι → ℝ) (f : ι → E → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, Continuous (f i)) (hn : ∀ i z, 0 ≤ f i z) (hi : ∀ i, Integrable (f i)) (t : E) :
    charFun (volume.withDensity (fun z => ENNReal.ofReal (∑ i, w i * f i z))) t =
      ∑ i, (w i : ℂ) * charFun (volume.withDensity (fun z => ENNReal.ofReal (f i z))) t := by
  rw [char_density _ (continuous_finset_sum _ fun i _ => continuous_const.mul (hc i))
    (fun z => Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hn i z))]
  have hI (i : ι) :
      Integrable (fun z => w i • f i z • Complex.exp (↑⟪z,t⟫ * Complex.I)) := by
    have h : Integrable (fun z => f i z • Complex.exp (↑⟪z,t⟫ * Complex.I)) := by
      apply (hi i).mono'
      · exact ((hc i).smul (by fun_prop : Continuous fun z => Complex.exp (↑⟪z,t⟫ * Complex.I))).aestronglyMeasurable
      · refine ae_of_all _ fun z => ?_
        rw [norm_smul,Complex.norm_exp_ofReal_mul_I,mul_one,Real.norm_eq_abs,
          abs_of_nonneg (hn i z)]
    exact h.smul _
  simp only [Finset.sum_smul, mul_smul]
  rw [integral_finset_sum _ (fun i _ => hI i)]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [integral_smul, Complex.real_smul, char_density _ (hc i) (hn i)])

/-- Relating the two natural expressions for the cardinality of the
inactive set. -/
theorem weight_eq (p : ℝ) (A : Finset (Fin m)) : Features.weight p A = weight p A := by
  simp [Features.weight, weight, Finset.card_compl]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem covariance_symm {N : E →L[ℝ] E} (hs : ∀ x y, ⟪x,N y⟫ = ⟪y,N x⟫)
    (d : Fin m → E) (A : Finset (Fin m)) (x y : E) :
    ⟪x,covariance N d A y⟫ = ⟪y,covariance N d A x⟫ := by
  simp only [covariance, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    inner_add_right, inner_sum, ContinuousLinearMap.smulRight_apply, innerSL_apply,
    real_inner_smul_right]
  rw [hs x y]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by
    rw [real_inner_comm (d i) y, real_inner_comm (d i) x, mul_comm])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem covariance_pos {N : E →L[ℝ] E} (hp : ∀ x, x ≠ 0 → 0 < ⟪x,N x⟫)
    (d : Fin m → E) (A : Finset (Fin m)) (x : E) (hx : x ≠ 0) :
    0 < ⟪x,covariance N d A x⟫ := by
  rw [covariance_form]
  exact add_pos_of_pos_of_nonneg (hp x hx) (Finset.sum_nonneg fun i _ => sq_nonneg _)

variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω]

/-- The transformed characteristic function from the scalar mixture law. -/
theorem observation_char (M : Model Θ Ω m n) (θ : Θ) (e : Vec n ≃L[ℝ] Vec n)
    (L N : Vec n →L[ℝ] Vec n) (hL : ∀ t y, ⟪L t,y⟫ = ⟪e y,t⟫)
    (hN : ∀ t, ⟪t,N t⟫ = ⟪L t,M.cov θ (L t)⟫) (t : Vec n) :
    charFun ((M.law θ).map e) t =
      ∑ A : Finset (Fin m), (weight (M.p θ) A : ℂ) *
        (Real.exp (-(1/2) * ⟪t,covariance N (fun i => e (M.D θ i)) A t⟫) : ℂ) := by
  have he : charFun ((M.law θ).map e) t =
      charFun ((M.law θ).map (fun y => ⟪L t,y⟫)) 1 := by
    have hproj : Measurable (fun y => ⟪L t,y⟫) := (continuous_const.inner continuous_id).measurable
    rw [charFun_apply, charFun_apply_real,
      integral_map e.continuous.measurable.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_map hproj.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    simp only [hL, Complex.ofReal_one, one_mul]
  rw [he, M.projection, mixture_char (M.activation θ).1.le (M.activation θ).2.le,
    Features.laplace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Complex.ofReal_mul, weight_eq, covariance_form, hN, Features.variance,
    NNReal.coe_add, NNReal.coe_sum, one_pow]
  have hs (i : Fin m) : (Direct.squares (L t) (M.D θ) i : ℝ) = ⟪t,e (M.D θ i)⟫^2 := by
    change ⟪L t,M.D θ i⟫^2 = _
    rw [hL, real_inner_comm]
  simp only [hs]
  rfl


/-- The integral, continuity and transform facts needed from a single
centred, positive definite Gaussian density. -/
def GaussianIdentity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ A : E →L[ℝ] E, (∀ x y, ⟪x,A y⟫ = ⟪y,A x⟫) →
    (∀ x, x ≠ 0 → 0 < ⟪x,A x⟫) →
    Continuous (gaussian A) ∧ (∀ z, 0 ≤ gaussian A z) ∧ Integrable (gaussian A) ∧
    ∀ t, charFun (volume.withDensity (fun z => ENNReal.ofReal (gaussian A z))) t =
      (Real.exp (-(1/2) * ⟪t,A t⟫) : ℂ)

/-- Density properties and characteristic function of the subset mixture,
for arbitrary transformed columns. -/
theorem subset_char (N : E →L[ℝ] E) (d : Fin m → E) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : ∀ x y, ⟪x,N y⟫ = ⟪y,N x⟫)
    (hN : ∀ x, x ≠ 0 → 0 < ⟪x,N x⟫) (hchar : GaussianIdentity E) :
    let f := fun z => ∑ A : Finset (Fin m), weight p A * gaussian (covariance N d A) z
    Continuous f ∧ (∀ z, 0 ≤ f z) ∧ Integrable f ∧
      ∀ t, charFun (volume.withDensity (fun z => ENNReal.ofReal (f z))) t =
        ∑ A : Finset (Fin m), (weight p A : ℂ) *
          (Real.exp (-(1/2) * ⟪t,covariance N d A t⟫) : ℂ) := by
  have h (A : Finset (Fin m)) := hchar (covariance N d A)
    (covariance_symm hs d A) (covariance_pos hN d A)
  have hw (A : Finset (Fin m)) : 0 ≤ weight p A :=
    by rw [← weight_eq]; exact Features.weight_nonneg hp hp' A
  refine ⟨continuous_finset_sum _ (fun i _ => continuous_const.mul (h i).1),
    fun z => Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ((h i).2.1 z),
    integrable_finset_sum _ (fun i _ => (h i).2.2.1.const_mul (weight p i)), fun t => ?_⟩
  rw [char_sum (weight p) (fun A => gaussian (covariance N d A)) hw
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2.1)]
  exact Finset.sum_congr rfl fun A _ => congrArg _ ((h A).2.2.2 t)

/-- Identification of the transformed joint law by characteristic-function
uniqueness. No Jacobian is required on the original observation space. -/
theorem density_of_char (M : Model Θ Ω m n) (θ : Θ) (e : Vec n ≃L[ℝ] Vec n)
    (L N : Vec n →L[ℝ] Vec n) (hL : ∀ t y, ⟪L t,y⟫ = ⟪e y,t⟫)
    (hs : ∀ x y, ⟪x,N y⟫ = ⟪y,N x⟫) (hp : ∀ x, x ≠ 0 → 0 < ⟪x,N x⟫)
    (hN : ∀ t, ⟪t,N t⟫ = ⟪L t,M.cov θ (L t)⟫) (hchar : GaussianIdentity (Vec n)) :
    (M.law θ).map e = volume.withDensity (fun z => ENNReal.ofReal
      (∑ A : Finset (Fin m), weight (M.p θ) A *
        gaussian (covariance N (fun i => e (M.D θ i)) A) z)) := by
  obtain ⟨_,_,hi,h⟩ := subset_char N (fun i => e (M.D θ i))
    (M.activation θ).1.le (M.activation θ).2.le hs hp hchar
  haveI := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  haveI := M.probability θ
  haveI : IsProbabilityMeasure (M.law θ) :=
    isProbabilityMeasure_map (signal_measurable (M.source θ) (M.D θ)).aemeasurable
  apply Measure.ext_of_charFun
  exact funext (fun t => (observation_char M θ e L N hL hN t).trans (h t).symm)


/-- The whitened law of the independent-source model is precisely the
Bernoulli-weighted subset mixture of centred Gaussian densities. -/
theorem density (M : Model Θ Ω m n) (θ : Θ) (e : Vec n ≃L[ℝ] Vec n)
    (L N : Vec n →L[ℝ] Vec n) (hL : ∀ t y, ⟪L t,y⟫ = ⟪e y,t⟫)
    (hs : ∀ x y, ⟪x,N y⟫ = ⟪y,N x⟫) (hp : ∀ x, x ≠ 0 → 0 < ⟪x,N x⟫)
    (hN : ∀ t, ⟪t,N t⟫ = ⟪L t,M.cov θ (L t)⟫) :
    (M.law θ).map e = volume.withDensity (fun z => ENNReal.ofReal
      (∑ A : Finset (Fin m), weight (M.p θ) A *
        gaussian (covariance N (fun i => e (M.D θ i)) A) z)) :=
  density_of_char M θ e L N hL hs hp hN Gaussian.char

end Calibration.Mixture
