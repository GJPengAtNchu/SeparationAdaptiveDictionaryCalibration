import Calibration.Rates
import Calibration.Testing

/-! The lower-bound design in Sections 5 and 6.
The path hypothesis quantifies over every admissible small scale and perturbation.
It retains the geometry and product-law information bounds as separate inputs. -/
noncomputable section
open MeasureTheory Real Calibration.Rates Calibration.Testing

namespace Calibration.Path

variable {Ω T Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace T]
variable {m : ℕ} {N Δ γ A s₀ η₀ a : ℝ}

def scale (m : ℕ) (N Δ A : ℝ) := A * max Δ (edge m N)
def perturb (m : ℕ) (N s γ : ℝ) := γ * noise N / s ^ m

theorem design (hm : 0 < m) (hn : 0 < N) (hA : 1 ≤ A) (ha : 1 ≤ a * A)
    (hγ : 0 < γ) (hη : γ ≤ η₀ * A ^ m)
    (hΔ : Δ ≤ s₀ / (2*A)) (he : edge m N ≤ s₀ / (2*A)) :
    let s := scale m N Δ A
    let η := perturb m N s γ
    (0 < s ∧ s ≤ s₀ / 2) ∧ (0 < η ∧ η ≤ η₀) ∧ Δ ≤ a*s ∧
      s*η = γ / A^(m-1) * rate m N Δ ∧ N * η^2 * s^(2*m) = γ^2 := by
  let x := max Δ (edge m N)
  have hx : 0 < x := lt_max_of_lt_right (edge_pos m hn)
  have hA' : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hs : 0 < A * x := mul_pos hA' hx
  have hnoise := noise_pos hn
  have hm₁ : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have heta : 0 < η₀ := pos_of_mul_pos_left (hγ.trans_le hη) (pow_nonneg hA'.le _)
  unfold scale perturb rate
  change (0 < A*x ∧ A*x ≤ s₀/2) ∧ (0 < γ * noise N / (A*x)^m ∧
    γ * noise N / (A*x)^m ≤ η₀) ∧ Δ ≤ a*(A*x) ∧
    (A*x)*(γ * noise N / (A*x)^m) = γ / A^(m-1) * (noise N / x^(m-1)) ∧
    N * (γ * noise N / (A*x)^m)^2 * (A*x)^(2*m) = γ^2
  refine ⟨⟨hs, ?_⟩, ⟨by positivity, ?_⟩, ?_, ?_, ?_⟩
  · have hm' := (le_div_iff₀ (by positivity : 0 < 2*A)).mp (show x ≤ s₀/(2*A) from max_le hΔ he)
    linarith
  · rw [div_le_iff₀ (pow_pos hs _), mul_pow, ← mul_assoc]
    apply mul_le_mul hη _ hnoise.le (by positivity)
    rw [← edge_pow hm hn]
    exact pow_le_pow_left₀ (edge_pos m hn).le (le_max_right _ _) _
  · calc
      Δ ≤ x := le_max_left _ _
      _ = 1 * x := (one_mul _).symm
      _ ≤ a * A * x := mul_le_mul_of_nonneg_right ha hx.le
      _ = a * (A * x) := mul_assoc _ _ _
  · rw [show (A*x)^m = (A*x)^(m-1) * (A*x) by rw [← pow_succ, hm₁], mul_pow]
    field_simp
    ring
  · have hpow : N * noise N ^ 2 = 1 := by
      rw [noise, inv_pow, Real.sq_sqrt hn.le, mul_inv_cancel₀ hn.ne']
    rw [Nat.mul_comm 2 m, pow_mul, div_pow, mul_assoc,
        div_mul_cancel₀ _ (by positivity), mul_pow]
    rw [mul_left_comm, hpow, mul_one]

variable [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
variable (law : Θ → Measure Ω) (target : Θ → T) [∀ θ, IsProbabilityMeasure (law θ)]

/-- Θ is the parameter class at threshold Δ, and law is the law of the full sample.
A small-scale path with the two numerical inequalities implies both minimax lower
bounds, with constants displayed and independent of Δ and N. -/
theorem minimax_lower (hm : 0 < m) (hn : 0 < N) (hA : 1 ≤ A) (ha : 1 ≤ a*A)
    (hγ : 0 < γ) (hη : γ ≤ η₀ * A ^ m)
    (hΔ : Δ ≤ s₀ / (2*A)) (he : edge m N ≤ s₀ / (2*A))
    {c K α : ℝ} (_hc : 0 < c) (hα : 0 ≤ α) (hhalf : α < 1/2)
    (hsmall : K * γ^2 ≤ ((1 - 2*α)/2)^2)
    (path : ∀ s η : ℝ, 0 < s → s ≤ s₀ → 0 < η → η ≤ η₀ → Δ ≤ a*s →
      ∃ x y, c*s*η ≤ dist (target x) (target y) ∧
        tv (law x) (law y) ^ 2 ≤ K * (N * η^2 * s^(2*m))) :
    (c * γ / A^(m-1) / 4) * rate m N Δ ≤ pointMinimax law target ∧
    (c * γ / A^(m-1) * ((1 - 2*α)/2)) * rate m N Δ ≤ diameterMinimax law target α := by
  obtain ⟨⟨hs, hs'⟩, ⟨het, het'⟩, hsep, hprod, hinfo⟩ := design hm hn hA ha hγ hη hΔ he
  obtain ⟨x, y, hd, htv⟩ := path _ _ hs (by linarith) het het' hsep
  rw [hinfo] at htv
  have htv' := le_of_sq_le_sq (htv.trans hsmall) (by linarith)
  rw [mul_assoc, hprod] at hd
  constructor
  · apply le_trans _ (point_minimax_lower law target x y)
    calc
      _ = (c * (γ / A^(m-1) * rate m N Δ)) * (1/2) / 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul hd (by linarith) (by norm_num) dist_nonneg) (by norm_num)
  · apply le_trans _ (diameter_minimax_lower law target x y hα)
    calc
      _ = (c * (γ / A^(m-1) * rate m N Δ)) * ((1 - 2*α)/2) := by ring
      _ ≤ _ := mul_le_mul hd (le_max_of_le_left (by linarith)) (by linarith) dist_nonneg

omit [MeasurableSpace T] [BorelSpace T] in
/-- The paper's exact divergence diagnostic for a given pair at 95% coverage.
There is no assertion about the accuracy of any numerical quadrature. -/
theorem n45 (x y : Θ) {χ : ℝ}
    (hχ : 0 < χ) (hn : N ≤ (0.405 : ℝ) / χ)
    (htv : tv (law x) (law y) ^ 2 ≤ N * χ / 2) :
    (0.45 : ℝ) * dist (target x) (target y) ≤ diameterMinimax law target 0.05 := by
  have h' := (le_div_iff₀ hχ).mp hn
  have ht : tv (law x) (law y) ≤ 0.45 :=
    le_of_sq_le_sq (by linarith) (by norm_num)
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (le_max_of_le_left (by linarith)) dist_nonneg)
    (diameter_minimax_lower law target x y (show (0 : ℝ) ≤ 0.05 by norm_num))

end Calibration.Path
