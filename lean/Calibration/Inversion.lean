import Calibration.Cancellation
import Calibration.Independent
import Calibration.Angles
import Mathlib.Analysis.Fourier.Inversion

/-!
# Inverting an angular characteristic function

The Fourier convention here uses frequencies in cycles, so the model
coordinates u, v, r must include the frequency scaling by 2π. The transform
identity is an input. Its integrability follows from the noise exponent.
-/
noncomputable section
namespace Calibration.Inversion
open MeasureTheory Set Calibration.Cancellation
open scoped FourierTransform RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {m : ℕ} {p g c : ℝ} {u v r : E → ℝ}

/-- Real part of the character in the inverse Fourier transform. -/
def kernel (z t : E) := Real.cos (2 * Real.pi * ⟪t, z⟫)

theorem log_nonpos (hp : 0 < p) (hp' : p < 1) (g a b z : ℝ) :
    angularLog p g a b z ≤ 0 := by
  unfold angularLog
  apply Real.log_nonpos (add_nonneg (sub_nonneg.mpr hp'.le) (mul_nonneg hp.le (Real.exp_pos _).le))
  have he : Real.exp ((-(g^2)/2)*(a * Real.cos z + b * Real.sin z)^2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)) (sq_nonneg _))
  linarith [mul_le_mul_of_nonneg_left he hp.le]

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The bound is uniform in both path parameters and all angular coordinates. -/
theorem cf_domination (hp : 0 < p) (hp' : p < 1)
    (hr : ∀ t, r t ≤ -c * ‖t‖ ^ 2) (x : Fin m → ℝ) (g : ℝ)
    (u v : E → ℝ) (t : E) (s : ℝ) :
    |angularCF x p g u v r t s| ≤ Real.exp (-c * ‖t‖ ^ 2) := by
  unfold angularCF logPath
  simp only [Function.comp_apply, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((add_le_of_nonpos_right (Finset.sum_nonpos
    fun _ _ => log_nonpos hp hp' _ _ _ _)).trans (hr t))

theorem invert (hp : 0 < p) (hp' : p < 1) (hc : 0 < c)
    (hr : ∀ t, r t ≤ -c * ‖t‖ ^ 2) {x : Fin m → ℝ} {s : ℝ}
    {f : E → ℝ} (hi : Integrable f) (hcont : Continuous f)
    (hft : ∀ t, 𝓕 (fun z => (f z : ℂ)) t = (angularCF x p g u v r t s : ℂ)) (z : E) :
    f z = ∫ t, kernel z t * angularCF x p g u v r t s := by
  let F : E → ℂ := fun z => (f z : ℂ)
  have hiF : Integrable F := hi.ofReal
  change ∀ t, 𝓕 F t = _ at hft
  have hg : Integrable (fun t : E => Real.exp (-c * ‖t‖ ^ 2)) := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (↑c : ℂ)) (by simpa using hc) 0 (0 : E)).norm
    simpa only [zero_mul, add_zero, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.norm_exp_ofReal] using h
  have hcFT : Continuous (𝓕 F) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ E)
      Real.continuous_fourierChar continuous_inner hiF
  have ht : Integrable (𝓕 F) := by
    apply hg.mono' hcFT.aestronglyMeasurable
    apply ae_of_all
    intro t
    rw [hft, Complex.norm_real, Real.norm_eq_abs]
    exact cf_domination hp hp' hr x g u v t s
  have hcontF : Continuous F := Complex.continuous_ofReal.comp hcont
  have heq : 𝓕⁻ (𝓕 F) z = F z := hiF.fourier_inversion ht hcontF.continuousAt
  rw [Real.fourierIntegralInv_eq] at heq
  have hi' : Integrable (fun t : E => Real.fourierChar ⟪t, z⟫ • (𝓕 F) t) := by
    have B : Continuous fun p : E × E => (- innerₗ E) p.1 p.2 := continuous_inner.neg
    simpa using (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar B z).2 ht
  calc
    f z = Complex.reCLM (F z) := rfl
    _ = ∫ t : E, Complex.reCLM (Real.fourierChar ⟪t,z⟫ • (𝓕 F) t) := by
      rw [← heq, Complex.reCLM.integral_comp_comm hi']
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      dsimp only
      rw [hft, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      change (Complex.exp _ * (_ : ℂ)).re = _
      simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, kernel]

/-- Family version of inversion with precisely the quantifiers used in
AngularLower.DensityInput.hinv. -/
theorem density_input_hinv (hp : 0 < p) (hp' : p < 1) (hc : 0 < c)
    (hr : ∀ t, r t ≤ -c * ‖t‖ ^ 2) {x : ℝ → Fin m → ℝ} {S H : ℝ}
    {f : ℝ → ℝ → E → ℝ} (hi : ∀ s ∈ Icc 0 S, ∀ b ∈ Icc 0 H, Integrable (f s b))
    (hcont : ∀ s ∈ Icc 0 S, ∀ b ∈ Icc 0 H, Continuous (f s b))
    (hft : ∀ s ∈ Icc 0 S, ∀ b ∈ Icc 0 H, ∀ t,
      𝓕 (fun z => (f s b z : ℂ)) t = (angularCF (x b) p g u v r t s : ℂ)) :
    ∀ z b, b ∈ Icc 0 H → ∀ s ∈ Icc 0 S,
      f s b z = ∫ t, kernel z t * angularCF (x b) p g u v r t s :=
  fun z b hb s hs => invert hp hp' hc hr (hi s hs b hb) (hcont s hs b hb) (hft s hs b hb) z

open scoped Topology

omit [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup E] in
/-- The differentiated angular factors are measurable in frequency.
Difference quotients suffice and no joint smoothness assumption is needed. -/
theorem measurable_deriv (hp : 0 < p) (hp' : p < 1)
    (hu : Measurable u) (hv : Measurable v) (hr : Measurable r) (x : Fin m → ℝ)
    (g : ℝ) (j : ℕ) (s : ℝ) :
    Measurable fun t => iteratedDeriv j (angularCF x p g u v r t) s := by
  let F := angularCF x p g u v r
  have smooth (t : E) (n : ℕ) : ContDiff ℝ n (F t) := by
    have h := angularLog_smooth hp hp' g (u t) (v t) n
    exact (contDiff_const.add (ContDiff.sum (s := Finset.univ)
      (fun i _ => h.comp (contDiff_const.mul contDiff_id)))).exp
  induction j generalizing s with
  | zero =>
    simp only [iteratedDeriv_zero, angularCF, Function.comp_apply, logPath, angularLog]
    fun_prop
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    apply measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ))
      (f := fun (h : ℝ) t =>
        h⁻¹ • (iteratedDeriv j (F t) (s+h) - iteratedDeriv j (F t) s))
    · exact fun h => measurable_const.smul ((ih (s+h)).sub (ih s))
    · apply tendsto_pi_nhds.mpr
      intro t
      exact ((ContDiff.differentiable_iteratedDeriv j (smooth t (j+1))
        (by exact_mod_cast j.lt_succ_self)) s).hasDerivAt.tendsto_slope_zero

/-- Supplies the measurability premise of differentiation under the integral. -/
theorem density_input_hmeas (hp : 0 < p) (hp' : p < 1)
    (hu : Measurable u) (hv : Measurable v) (hr : Measurable r)
    (x : ℝ → Fin m → ℝ) (g H : ℝ) (k : ℕ) (U : Set ℝ) :
    ∀ z b, b ∈ Icc 0 H → ∀ j ≤ k, ∀ s ∈ U, AEStronglyMeasurable
      (fun t => kernel z t * iteratedDeriv j (angularCF (x b) p g u v r t) s) volume := by
  intro z b _ j _ s _
  have hk : Continuous (kernel z) := by unfold kernel; fun_prop
  exact (hk.measurable.mul (measurable_deriv hp hp' hu hv hr (x b) g j s)).aestronglyMeasurable


open Calibration.Directions Calibration.Independent Calibration.Features
variable {Ω Θ : Type*} [MeasurableSpace Ω] [TopologicalSpace Θ] {n : ℕ}

/-- The frequency map L is the adjoint of the coordinate change multiplied
by the factor 2π. This identity includes arbitrary whitening maps. -/
theorem transform_projection (μ : Measure (Vec n)) (e : Vec n ≃ᵐ E)
    (L : E → Vec n) (hL : ∀ t y, ⟪L t,y⟫ = 2 * Real.pi * ⟪e y,t⟫)
    {f : E → ℝ} (hf : Measurable f) (hnn : ∀ z, 0 ≤ f z)
    (hdens : μ.map e = volume.withDensity (fun z => ENNReal.ofReal (f z))) (t : E) :
    𝓕 (fun z => (f z : ℂ)) t = charFun (μ.map fun y => ⟪L t,y⟫) (-1) := by
  let w := fun z : E => Complex.exp ((↑(2 * Real.pi * -⟪z,t⟫) : ℂ) * Complex.I)
  have hw : Continuous w := by unfold w; fun_prop
  have hproj : Measurable fun y => ⟪L t,y⟫ := (continuous_const.inner continuous_id).measurable
  calc
    _ = ∫ z, w z ∂μ.map e := by
      rw [Real.fourierIntegral_eq, hdens, integral_withDensity_eq_integral_toReal_smul
        hf.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      apply ae_of_all
      intro z
      simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
        ENNReal.toReal_ofReal (hnn z), Complex.real_smul, w, mul_comm]
    _ = _ := by
      rw [charFun_apply_real, integral_map e.measurable.aemeasurable hw.aestronglyMeasurable,
        integral_map hproj.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      simp [w, hL]

def coord (L : E → Vec n) (i : Fin n) (t : E) : ℝ :=
  ⟪L t, EuclideanSpace.single i (1 : ℝ)⟫

/-- On an angular dictionary, the transform of the density is a real
exponential of a sum, derived directly from the independent-source model. -/
theorem transform_angular (M : Model Θ Ω m n) (θ : Θ)
    (e : Vec n ≃ᵐ E) (L : E → Vec n) (hL : ∀ t y, ⟪L t,y⟫ = 2 * Real.pi * ⟪e y,t⟫)
    {f : E → ℝ} (hf : Measurable f) (hnn : ∀ z, 0 ≤ f z)
    (hdens : (M.law θ).map e = volume.withDensity (fun z => ENNReal.ofReal (f z)))
    {s : ℝ} {x : Fin m → ℝ} (hD : M.D θ = Angles.path M.hn g s x) (t : E) :
    𝓕 (fun z => (f z : ℂ)) t = (angularCF x (M.p θ) g
      (coord L ⟨0, by have := M.hn; omega⟩) (coord L ⟨1, by have := M.hn; omega⟩)
      (fun q => -(1/2) * (M.noiseVar θ (L q) : ℝ)) t s : ℂ) := by
  obtain ⟨hp,hp'⟩ := M.activation θ
  rw [transform_projection _ e L hL hf hnn hdens, M.projection, mixture_char hp.le hp'.le,
    laplace_factorization, hD]
  simp only [angularCF, Function.comp_apply, logPath, Real.exp_add, Real.exp_sum, neg_sq, one_pow]
  apply congrArg Complex.ofReal
  apply congrArg (fun a => Real.exp (-(1/2) * (M.noiseVar θ (L t) : ℝ)) * a)
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold angularLog
  have hsub := sub_pos.mpr hp'
  rw [Real.exp_log (by positivity), add_comm]
  congr 3
  change -(1/2) * ⟪L t, Angles.path M.hn g s x i⟫ ^ 2 = _
  simp only [Angles.path, Angles.direction, coord, inner_add_right, real_inner_smul_right,
    mul_comm s (x i)]
  ring


/-- A continuous nonnegative version of a probability density is integrable. -/
theorem integrable_density {μ : Measure (Vec n)} [IsProbabilityMeasure μ]
    (e : Vec n ≃ᵐ E) {f : E → ℝ} (hf : Measurable f) (hnn : ∀ z, 0 ≤ f z)
    (hdens : μ.map e = volume.withDensity (fun z => ENNReal.ofReal (f z))) :
    Integrable f := by
  haveI := isProbabilityMeasure_map (μ := μ) e.measurable.aemeasurable
  have hμ := measure_univ (μ := μ.map e)
  rw [hdens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hμ
  have hi := integrable_toReal_of_lintegral_ne_top hf.ennreal_ofReal.aemeasurable
    (hμ.trans_ne ENNReal.one_ne_top)
  simpa only [ENNReal.toReal_ofReal (hnn _)] using hi

omit [BorelSpace E] in
/-- Positive definiteness in the original coordinates yields a strictly
decaying Gaussian majorant in transformed coordinates. The proof also
handles a zero-dimensional frequency space. -/
theorem noise_decay (e : Vec n ≃ᵐ E) (L : E →L[ℝ] Vec n)
    (hL : ∀ t y, ⟪L t,y⟫ = 2 * Real.pi * ⟪e y,t⟫)
    (A : Vec n →L[ℝ] Vec n) (hpos : ∀ y ≠ 0, 0 < ⟪y,A y⟫) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, -(1/2) * ⟪L t,A (L t)⟫ ≤ -c * ‖t‖^2 := by
  let Q : E → ℝ := fun t => ⟪L t,A (L t)⟫
  have hQ : Continuous Q := L.continuous.inner (A.continuous.comp L.continuous)
  have hgt : ∀ t ≠ 0, 0 < Q t := by
    intro t ht
    apply hpos
    intro h
    have he := hL t (e.symm t)
    rw [h, inner_zero_left, e.apply_symm_apply, real_inner_self_eq_norm_sq] at he
    have : 0 < 2 * Real.pi * ‖t‖ ^ 2 := by positivity
    exact this.ne he
  have hunit (t : E) (ht : t ≠ 0) : ‖t‖⁻¹ • t ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]
  by_cases hn : (Metric.sphere (0 : E) 1).Nonempty
  · obtain ⟨x,hx,hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hn hQ.continuousOn
    have hx' : x ≠ 0 := fun h => by simp [h] at hx
    refine ⟨Q x / 2, half_pos (hgt x hx'), fun t => ?_⟩
    by_cases ht : t = 0
    · simp [ht]
    have h := mul_le_mul_of_nonneg_left (hmin (hunit t ht)) (sq_nonneg ‖t‖)
    have he : ‖t‖^2 * Q (‖t‖⁻¹ • t) = ⟪L t,A (L t)⟫ := by
      simp only [Q, map_smul, real_inner_smul_left, real_inner_smul_right]
      have hne := norm_ne_zero_iff.mpr ht
      field_simp
      ring
    rw [he] at h
    linarith
  · refine ⟨1, one_pos, fun t => ?_⟩
    have ht : t = 0 := Classical.byContradiction fun h => hn ⟨_, hunit t h⟩
    simp [ht]

/-- Pointwise inverse formula from the generative model for a path
dictionary, under positive definite noise and a continuous density
in the chosen coordinates. -/
theorem model_invert (M : Model Θ Ω m n) (θ : Θ)
    (e : Vec n ≃ᵐ E) (L : E →L[ℝ] Vec n) (hL : ∀ t y, ⟪L t,y⟫ = 2 * Real.pi * ⟪e y,t⟫)
    {f : E → ℝ} (hf : Continuous f) (hnn : ∀ z, 0 ≤ f z)
    (hdens : (M.law θ).map e = volume.withDensity (fun z => ENNReal.ofReal (f z)))
    {s : ℝ} {x : Fin m → ℝ} (hD : M.D θ = Angles.path M.hn g s x)
    (hpos : ∀ y ≠ 0, 0 < ⟪y,M.cov θ y⟫) (z : E) :
    f z = ∫ t, kernel z t * angularCF x (M.p θ) g
      (coord L ⟨0, by have := M.hn; omega⟩) (coord L ⟨1, by have := M.hn; omega⟩)
      (fun q => -(1/2) * (M.noiseVar θ (L q) : ℝ)) t s := by
  letI := M.probability θ
  haveI : IsProbabilityMeasure (M.law θ) :=
    isProbabilityMeasure_map (signal_measurable (M.source θ) (M.D θ)).aemeasurable
  obtain ⟨c, hc, hdec⟩ := noise_decay e L hL (M.cov θ) hpos
  exact invert (M.activation θ).1 (M.activation θ).2 hc hdec
    (integrable_density e hf.measurable hnn hdens) hf
    (transform_angular M θ e L hL hf.measurable hnn hdens hD) z


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every continuous linear whitening map has a frequency map satisfying
the precise normalization used in the preceding formulas. -/
theorem scaled_adjoint (e : Vec n →L[ℝ] E) :
    ∃ L : E →L[ℝ] Vec n, ∀ t y, ⟪L t,y⟫ = 2 * Real.pi * ⟪e y,t⟫ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine ⟨(2 * Real.pi : ℝ) •
    ∑ i, (innerSL ℝ (e (b i))).smulRight (b i), fun t y => ?_⟩
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, real_inner_smul_left, sum_inner]
  congr 1
  conv_rhs => rw [← b.sum_repr y, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, real_inner_smul_left, b.repr_apply_apply, mul_comm]
  rfl

end Calibration.Inversion
