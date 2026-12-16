import Calibration.Product
import Calibration.Cancellation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Transfer from whitened densities to full-sample lower bounds

An invertible measurable change of coordinates preserves the likelihood calculation.
This connects a Lebesgue density estimate on the whitened model to the pair of raw
observation laws in the statistical decision problem.
-/

noncomputable section
open MeasureTheory Set Calibration.Rates
namespace Calibration.Likelihood

section Densities

variable {V : Type*} [MeasureSpace V]

/-- A strictly positive density with respect to the reference volume. -/
structure Density (P : Measure V) (f : V → ℝ) : Prop where
  pos : ∀ z, 0 < f z
  meas : Measurable f
  law : P = volume.withDensity (fun z => ENNReal.ofReal (f z))

variable {P Q : Measure V} {f g : V → ℝ}

theorem Density.integrable_iff (hf : Density P f) (u : V → ℝ) :
    Integrable u P ↔ Integrable (fun x => f x * u x) := by
  rw [hf.law, integrable_withDensity_iff_integrable_smul' hf.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (le_of_lt (hf.pos _))]

theorem Density.integrable [IsProbabilityMeasure P] (hf : Density P f) :
    Integrable f := by
  simpa using (hf.integrable_iff (fun _ => 1)).mp (integrable_const _)

theorem Density.setIntegral (hf : Density P f) (u : V → ℝ) {E : Set V}
    (hE : MeasurableSet E) :
    (∫ x in E, u x ∂P) = ∫ x in E, f x * u x := by
  rw [hf.law, setIntegral_withDensity_eq_setIntegral_toReal_smul hf.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) u hE]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (le_of_lt (hf.pos _))]

theorem Density.integral (hf : Density P f) (u : V → ℝ) :
    (∫ x, u x ∂P) = ∫ x, f x * u x := by
  simpa only [setIntegral_univ] using hf.setIntegral u MeasurableSet.univ

theorem Density.measure_event (hf : Density P f) {E : Set V}
    (hE : MeasurableSet E) : P.real E = ∫ x in E, f x := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    hf.setIntegral (fun _ => 1) hE

/-- The ratio f/g integrates against Q to the P-mass of every measurable set.
The second moment follows from integrability of the Pearson integrand. -/
theorem density_ratio [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hf : Density P f) (hg : Density Q g)
    (hχ : Integrable (fun z => (f z - g z)^2 / g z)) :
    let L := fun z => f z / g z
    (∀ z, 0 ≤ L z) ∧ Integrable L Q ∧ Integrable (fun z => L z ^ 2) Q ∧
      (∀ E : Set V, MeasurableSet E → P.real E = ∫ z in E, L z ∂Q) ∧
      (∫ z, (L z - 1)^2 ∂Q) = ∫ z, (f z - g z)^2 / g z := by
  intro L
  have h₁ (z : V) : g z * L z = f z := mul_div_cancel₀ _ (hg.pos z).ne'
  have h₂ (z : V) : g z * (L z - 1)^2 = (f z - g z)^2 / g z := by
    unfold L
    field_simp [(hg.pos z).ne']
    ring
  have h₃ : (fun z => g z * L z ^ 2) =
      ((fun z => (f z - g z)^2 / g z) + fun z => 2 * f z) - g := by
    funext z
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [← h₂, ← h₁]
    ring
  refine ⟨fun z => (div_pos (hf.pos z) (hg.pos z)).le, ?_, ?_, ?_, ?_⟩
  · rw [hg.integrable_iff]
    simpa only [h₁] using hf.integrable
  · rw [hg.integrable_iff, h₃]
    exact (hχ.add (hf.integrable.const_mul _)).sub hg.integrable
  · intro E hE
    rw [hf.measure_event hE, hg.setIntegral _ hE]
    simp only [h₁]
  · rw [hg.integral]
    simp only [h₂]

end Densities

section Transfer

variable {V Ω T Θ : Type*} [MeasureSpace V] [MeasurableSpace Ω]
variable {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
variable {f g : V → ℝ}

/-- The likelihood and its second moment transfer through a common measurable
equivalence. In the paper this is the fixed, invertible whitening map. -/
theorem raw_ratio (e : Ω ≃ᵐ V) (hf : Density (P.map e) f) (hg : Density (Q.map e) g)
    (hχ : Integrable (fun z => (f z - g z)^2 / g z)) :
    let L := fun w => f (e w) / g (e w)
    (∀ w, 0 ≤ L w) ∧ Integrable L Q ∧ Integrable (fun w => L w ^ 2) Q ∧
      (∀ E : Set Ω, MeasurableSet E → P.real E = ∫ w in E, L w ∂Q) ∧
      (∫ w, (L w - 1)^2 ∂Q) = ∫ z, (f z - g z)^2 / g z := by
  haveI : IsProbabilityMeasure (P.map e) := isProbabilityMeasure_map e.measurable.aemeasurable
  haveI : IsProbabilityMeasure (Q.map e) := isProbabilityMeasure_map e.measurable.aemeasurable
  obtain ⟨hn, hi, hi₂, hevent, hχ'⟩ := density_ratio hf hg hχ
  refine ⟨fun w => hn (e w), e.measurableEmbedding.integrable_map_iff.mp hi,
    e.measurableEmbedding.integrable_map_iff.mp hi₂, ?_, ?_⟩
  · intro E hE
    have h := hevent (e '' E) (e.measurableSet_image.mpr hE)
    rw [setIntegral_map_equiv, map_measureReal_apply e.measurable
      (e.measurableSet_image.mpr hE), preimage_image_eq _ e.injective] at h
    exact h
  · rw [integral_map_equiv] at hχ'
    exact hχ'



variable [PseudoMetricSpace T] [CompactSpace T]
variable (law : Θ → Measure Ω) (target : Θ → T) [∀ θ, IsProbabilityMeasure (law θ)]

/-- The sample diagnostic can be stated using the same Lebesgue integral as in the paper,
even when the laws on which statistical procedures operate are in raw coordinates. -/
theorem n45_whitened (N : ℕ) (x y : Θ) (e : Ω ≃ᵐ V)
    (hf : Density ((law x).map e) f) (hg : Density ((law y).map e) g)
    (hi : Integrable (fun z => (f z - g z)^2 / g z))
    (hp : 0 < ∫ z, (f z - g z)^2 / g z)
    (hn : (N : ℝ) ≤ (0.405 : ℝ) / (∫ z, (f z - g z)^2 / g z)) :
    (0.45 : ℝ) * dist (target x) (target y) ≤
      Testing.diameterMinimax (fun θ => Measure.pi (fun _ : Fin N => law θ)) target 0.05 := by
  obtain ⟨hnonneg, hint, hint₂, hevent, hχ⟩ := raw_ratio e hf hg hi
  rw [← hχ] at hp hn
  exact Product.n45_iid law target N x y _ hnonneg hint hint₂ hevent hp hn

variable [MeasurableSpace T] [BorelSpace T]

/-- Sharp lower bounds from the one-observation density path. All losses and all
infima over statistical procedures use the raw sample space. -/
theorem minimax_whitened (e : Ω ≃ᵐ V) {m N : ℕ} {Δ γ A s₀ η₀ a c K α : ℝ}
    (hm : 0 < m) (hn : 0 < N) (hA : 1 ≤ A) (ha : 1 ≤ a*A)
    (hγ : 0 < γ) (hη : γ ≤ η₀ * A ^ m)
    (hΔ : Δ ≤ s₀ / (2*A)) (he : edge m N ≤ s₀ / (2*A))
    (hc : 0 < c) (hα : 0 ≤ α) (hhalf : α < 1/2)
    (hsmall : K / 2 * γ^2 ≤ ((1 - 2*α)/2)^2)
    (path : ∀ s η : ℝ, 0 < s → s ≤ s₀ → 0 < η → η ≤ η₀ → Δ ≤ a*s →
      ∃ (x y : Θ) (u v : V → ℝ), c*s*η ≤ dist (target x) (target y) ∧
        Density ((law x).map e) u ∧ Density ((law y).map e) v ∧
        Cancellation.PearsonAtMost u v (K * η^2 * s^(2*m))) :
    let sample := fun θ => Measure.pi (fun _ : Fin N => law θ)
    (c * γ / A^(m-1) / 4) * rate m N Δ ≤ Testing.pointMinimax sample target ∧
    (c * γ / A^(m-1) * ((1 - 2*α)/2)) * rate m N Δ ≤
      Testing.diameterMinimax sample target α := by
  apply Product.minimax_iid law target hm hn hA ha hγ hη hΔ he hc hα hhalf hsmall
  intro s η hs hs₀ hη' hη₀ hsep
  obtain ⟨x, y, u, v, hd, hu, hv, hint, hbound⟩ := path s η hs hs₀ hη' hη₀ hsep
  obtain ⟨hnonneg, hi, hi₂, hevent, hχ⟩ := raw_ratio e hu hv hint
  exact ⟨x, y, _, hd, hnonneg, hi, hi₂, hevent, hχ.trans_le hbound⟩

end Transfer



section Angular

open Calibration.Cancellation

variable {V Ω T Θ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace Ω] [PseudoMetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
variable (law : Θ → Measure Ω) (target : Θ → T) [∀ θ, IsProbabilityMeasure (law θ)]

/-- Conditional lower theorem for m = n+1 sources. The analytic input consists of a
root family, a density on a scale rectangle, derivative transfer, smoothness, and envelopes.
The geometric input supplies separated parameters in the restricted class whose whitened
laws have the specified densities. Neither Pearson nor product-TV bounds are assumed. -/
theorem minimax_angular (e : Ω ≃ᵐ V) {n N d : ℕ}
    {Δ γ A s₀ η₀ a c α p g B D : ℝ} {U : Set ℝ}
    (hn : 0 < N) (hA : 1 ≤ A) (ha : 1 ≤ a*A) (hγ : 0 < γ)
    (hη : γ ≤ η₀ * A ^ (n+1)) (hΔ : Δ ≤ s₀ / (2*A))
    (he : edge (n+1) N ≤ s₀ / (2*A))
    (hc : 0 < c) (hα : 0 ≤ α) (hhalf : α < 1/2)
    (hsmall : pearsonConstant V B D d / 2 * γ^2 ≤ ((1 - 2*α)/2)^2)
    (hp : 0 < p) (hp' : p < 1) (hB : 0 ≤ B) (hD : 0 < D)
    (hU : IsOpen U) (hseg : Icc 0 η₀ ⊆ U)
    (u v r : V → ℝ) (x : ℝ → Fin (n+1) → ℝ)
    (hroot : ∀ w ∈ U, rootPoly (x w) = rootPoly (x 0) + Polynomial.C w)
    (F : V → (V → ℝ) → ℝ) (f : ℝ → ℝ → V → ℝ)
    (hmeas : ∀ s ∈ Ioc 0 s₀, ∀ w ∈ U, Measurable (f s w))
    (hdiff : ∀ s ∈ Ioc 0 s₀, ∀ z w, w ∈ U → DifferentiableAt ℝ (fun t => f s t z) w)
    (hsmooth : ∀ s ∈ Ioc 0 s₀, ∀ z w, w ∈ U →
      ContDiffOn ℝ (n + 1) (fun t => deriv (fun b => f t b z) w) (Icc 0 s))
    (htransfer : ∀ s ∈ Ioc 0 s₀, ∀ z w, w ∈ U → ∀ k : ℕ, k < n+1 →
      iteratedDerivWithin k (fun t => f t w z) (Icc 0 s) 0 =
        F z (frequencyDerivative (x w) p g u v r k))
    (hcommute : ∀ s ∈ Ioc 0 s₀, ∀ z w, w ∈ U → ∀ k : ℕ, k < n+1 →
      iteratedDerivWithin k (fun t => deriv (fun b => f t b z) w) (Icc 0 s) 0 =
        deriv (fun b => iteratedDerivWithin k (fun t => f t b z) (Icc 0 s) 0) w)
    (henvelope : ∀ s ∈ Ioc 0 s₀, ∀ z w, w ∈ U → ∀ t ∈ Icc 0 s,
      ‖iteratedDerivWithin (n+1) (fun q => deriv (fun b => f q b z) w) (Icc 0 s) t‖ ≤
        B * (1 + ‖z‖ ^ d) * Real.exp (-2 * ‖z‖ ^ 2 / 5))
    (hfloor : ∀ s ∈ Ioc 0 s₀, ∀ w ∈ U, ∀ z, D * Real.exp (-2 * ‖z‖ ^ 2 / 3) ≤ f s w z)
    (hpath : ∀ s η : ℝ, s ∈ Ioc 0 s₀ → η ∈ Ioc 0 η₀ → Δ ≤ a*s →
      ∃ b b' : Θ, c*s*η ≤ dist (target b) (target b') ∧
        (law b).map e = volume.withDensity (fun z => ENNReal.ofReal (f s 0 z)) ∧
        (law b').map e = volume.withDensity (fun z => ENNReal.ofReal (f s η z))) :
    let sample := fun θ => Measure.pi (fun _ : Fin N => law θ)
    (c * γ / A^n / 4) * rate (n+1) N Δ ≤ Testing.pointMinimax sample target ∧
    (c * γ / A^n * ((1 - 2*α)/2)) * rate (n+1) N Δ ≤
      Testing.diameterMinimax sample target α := by
  apply minimax_whitened law target e (Nat.succ_pos n) hn hA ha hγ hη hΔ he hc hα hhalf hsmall
  intro s η hs hs₀ hη' hη₀ hsep
  have hsI : s ∈ Ioc 0 s₀ := ⟨hs, hs₀⟩
  have hI : uIcc 0 η ⊆ U := by
    rw [uIcc_of_le hη'.le]
    exact (Icc_subset_Icc_right hη₀).trans hseg
  have hpos (w : ℝ) (hw : w ∈ U) (z : V) : 0 < f s w z :=
    lt_of_lt_of_le (by positivity) (hfloor s hsI w hw z)
  obtain ⟨b, b', hd, hb, hb'⟩ := hpath s η hsI ⟨hη', hη₀⟩ hsep
  have h0 := hI left_mem_uIcc
  have h1 := hI right_mem_uIcc
  refine ⟨b, b', f s 0, f s η, hd, ⟨hpos 0 h0, hmeas s hsI 0 h0, hb⟩,
    ⟨hpos η h1, hmeas s hsI η h1, hb'⟩, ?_⟩
  exact (pearson_from_angular hs.le hU hI hp hp' hB hD u v r x hroot F f
    (hmeas s hsI) (hdiff s hsI) (hsmooth s hsI) (htransfer s hsI)
    (hcommute s hsI) (henvelope s hsI) (hfloor s hsI)).1

end Angular

end Calibration.Likelihood
