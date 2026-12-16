import Calibration.Information
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Pearson divergence of the original observation laws

We identify the Radon–Nikodym derivative on the observation space by
pulling back the ratio of the two positive densities. This gives a
coordinate-independent divergence for Corollary 5.2.
-/

noncomputable section
namespace Calibration.Pearson
open MeasureTheory Likelihood

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasureSpace V]

/-- Real-valued Pearson divergence on absolutely continuous pairs with
square-integrable likelihood ratio. Both conditions are proved below. -/
def div (P Q : Measure Ω) : ℝ := ∫ w, ((P.rnDeriv Q w).toReal - 1)^2 ∂Q

variable {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : V → ℝ}

theorem representation (e : Ω ≃ᵐ V) (hf : Density (P.map e) f) (hg : Density (Q.map e) g)
    (hi : Integrable (fun z => (f z - g z)^2 / g z)) :
    P = Q.withDensity (fun w => ENNReal.ofReal (f (e w) / g (e w))) := by
  obtain ⟨hn, hL, _, hset, _⟩ := raw_ratio e hf hg hi
  ext s hs
  rw [withDensity_apply _ hs, ← ofReal_measureReal (measure_ne_top P s), hset s hs]
  exact ofReal_integral_eq_lintegral_ofReal hL.integrableOn (ae_of_all _ hn)

theorem ac (e : Ω ≃ᵐ V) (hf : Density (P.map e) f) (hg : Density (Q.map e) g)
    (hi : Integrable (fun z => (f z - g z)^2 / g z)) : P ≪ Q := by
  rw [representation e hf hg hi]
  exact withDensity_absolutelyContinuous _ _

theorem ratio (e : Ω ≃ᵐ V) (hf : Density (P.map e) f) (hg : Density (Q.map e) g)
    (hi : Integrable (fun z => (f z - g z)^2 / g z)) :
    ∀ᵐ w ∂Q, (P.rnDeriv Q w).toReal = f (e w) / g (e w) := by
  rw [representation e hf hg hi]
  have hm : Measurable (fun w => f (e w) / g (e w)) :=
    (hf.meas.comp e.measurable).div (hg.meas.comp e.measurable)
  filter_upwards [Measure.rnDeriv_withDensity Q hm.ennreal_ofReal] with w hw
  rw [hw]
  exact ENNReal.toReal_ofReal (div_pos (hf.pos _) (hg.pos _)).le

theorem square_integrable (e : Ω ≃ᵐ V) (hf : Density (P.map e) f) (hg : Density (Q.map e) g)
    (hi : Integrable (fun z => (f z - g z)^2 / g z)) :
    Integrable (fun w => (P.rnDeriv Q w).toReal ^ 2) Q := by
  apply (raw_ratio e hf hg hi).2.2.1.congr
  filter_upwards [ratio e hf hg hi] with w hw
  simp only [hw]

/-- The expression calculated in whitened coordinates equals the divergence
of the two original observation laws. -/
theorem eq (e : Ω ≃ᵐ V) (hf : Density (P.map e) f) (hg : Density (Q.map e) g)
    (hi : Integrable (fun z => (f z - g z)^2 / g z)) : div P Q = Information.chi f g := by
  unfold div Information.chi
  refine Eq.trans (integral_congr_ae ?_) (raw_ratio e hf hg hi).2.2.2.2
  filter_upwards [ratio e hf hg hi] with w hw
  simp only [hw]

end Calibration.Pearson
