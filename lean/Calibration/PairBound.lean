import Calibration.Pearson
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The two-point sample-size diagnostic in Section 6

The criterion is the infimum over all honest regions based on the full
sample. The parameter type may be any class containing the two points.
The divergence is evaluated on the original single-observation laws.
-/

noncomputable section
namespace Calibration.PairBound
open MeasureTheory Testing

variable {Ω Θ T : Type*} [MeasurableSpace Ω] [PseudoMetricSpace T] [CompactSpace T]

/-- The real-valued formula applies exactly on the finite-divergence domain. -/
def FinitePearson (P Q : Measure Ω) : Prop :=
  P ≪ Q ∧ Integrable (fun w => (P.rnDeriv Q w).toReal ^ 2) Q

theorem of_density {V : Type*} [MeasureSpace V] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f g : V → ℝ}
    (e : Ω ≃ᵐ V) (hf : Likelihood.Density (P.map e) f) (hg : Likelihood.Density (Q.map e) g)
    (hi : Integrable (fun z => (f z - g z)^2 / g z)) : FinitePearson P Q :=
  ⟨Pearson.ac e hf hg hi, Pearson.square_integrable e hf hg hi⟩

theorem tv_bound {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (N : ℕ) (h : FinitePearson P Q) :
    tv (Measure.pi (fun _ : Fin N => P)) (Measure.pi (fun _ : Fin N => Q)) ^ 2 ≤
      (N : ℝ) * Pearson.div P Q / 2 := by
  have hL : Integrable (fun w => (P.rnDeriv Q w).toReal) Q :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top P Set.univ))
  exact Product.product_tv_sq N _ (fun _ => ENNReal.toReal_nonneg) hL h.2
    (fun A _ => (Measure.setIntegral_toReal_rnDeriv h.1 A).symm)

variable (law : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (law θ)] (target : Θ → T)

/-- Equation 'eq:pairbound' with the positive part, for every confidence level. -/
theorem pairbound (N : ℕ) (x y : Θ) {α : ℝ} (hα : 0 ≤ α)
    (h : FinitePearson (law x) (law y)) :
    dist (target x) (target y) *
      max (1 - 2*α - Real.sqrt (N * Pearson.div (law x) (law y) / 2)) 0 ≤
      diameterMinimax (fun θ => Measure.pi (fun _ : Fin N => law θ)) target α := by
  refine le_trans ?_ (diameter_minimax_lower _ target x y hα)
  exact mul_le_mul_of_nonneg_left
    (max_le_max (sub_le_sub_left (Real.le_sqrt_of_sq_le (tv_bound N h)) _) le_rfl) dist_nonneg

open scoped Classical in
/-- Without a finite Pearson divergence, the positive part in the paper is zero.
In particular, no absolute continuity of the entire model family is needed. -/
theorem any_pair (N : ℕ) (x y : Θ) {α : ℝ} (hα : 0 ≤ α) :
    (if FinitePearson (law x) (law y) then
       dist (target x) (target y) *
         max (1 - 2*α - Real.sqrt (N * Pearson.div (law x) (law y) / 2)) 0
     else (0 : ℝ)) ≤
      diameterMinimax (fun θ => Measure.pi (fun _ : Fin N => law θ)) target α := by
  split
  · exact pairbound law target N x y hα (by assumption)
  · exact le_trans (mul_nonneg dist_nonneg (le_max_right _ _))
      (diameter_minimax_lower _ target x y hα)

/-- The same lower bound in a restricted class, with honesty only on that class. -/
theorem restricted (U : Set Θ) (N : ℕ) (x y : Θ) (hx : x ∈ U) (hy : y ∈ U)
    {α : ℝ} (hα : 0 ≤ α) (h : FinitePearson (law x) (law y)) :
    dist (target x) (target y) *
      max (1 - 2*α - Real.sqrt (N * Pearson.div (law x) (law y) / 2)) 0 ≤
      diameterMinimax (fun θ : U => Measure.pi (fun _ : Fin N => law θ.val))
        (fun θ : U => target θ.val) α :=
  pairbound (fun θ : U => law θ.val) (fun θ : U => target θ.val) N ⟨x,hx⟩ ⟨y,hy⟩ hα h

/-- Section 6 at confidence level 0.95 and exact positive divergence. -/
theorem n45 (N : ℕ) (x y : Θ) (h : FinitePearson (law x) (law y))
    (hp : 0 < Pearson.div (law x) (law y))
    (hn : (N : ℝ) ≤ 0.405 / Pearson.div (law x) (law y)) :
    0.45 * dist (target x) (target y) ≤
      diameterMinimax (fun θ => Measure.pi (fun _ : Fin N => law θ)) target 0.05 :=
  Path.n45 _ target x y hp hn (tv_bound N h)

/-- The sample threshold is necessary for strict improvement. -/
theorem necessary (N : ℕ) (x y : Θ) (h : FinitePearson (law x) (law y))
    (hp : 0 < Pearson.div (law x) (law y))
    (hsmall : diameterMinimax (fun θ => Measure.pi (fun _ : Fin N => law θ)) target 0.05 <
      0.45 * dist (target x) (target y)) :
    0.405 / Pearson.div (law x) (law y) < (N : ℝ) :=
  lt_of_not_ge fun hn => not_le_of_gt hsmall (n45 law target N x y h hp hn)

end Calibration.PairBound
