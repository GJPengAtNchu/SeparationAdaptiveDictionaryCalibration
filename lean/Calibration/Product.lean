import Calibration.Path

/-!
# Product-law consequences of the one-observation Pearson bound

A finite-product calculation proves the TV inequality used in Section 5
without invoking KL divergence. A quadratic test on one event handles the case
where the direct small-Pearson calculation no longer suffices.
-/
noncomputable section
open MeasureTheory Set Calibration.Testing Calibration.Rates
namespace Calibration.Product

variable {Ω T Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace T]
variable {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem tv_nonneg (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ tv P Q :=
  (abs_nonneg _).trans (event_le_tv (P := P) (Q := Q) MeasurableSet.univ)

omit [IsProbabilityMeasure P] in
private theorem event_quadratic (L : Ω → ℝ)
    (hi : Integrable L Q) (hi₂ : Integrable (fun w => L w ^ 2) Q)
    (hlaw : ∀ A : Set Ω, MeasurableSet A → P.real A = ∫ w in A, L w ∂Q)
    {A : Set Ω} (hA : MeasurableSet A) (b : ℝ) :
    2 * b * P.real A - b^2 * Q.real A ≤ ∫ w, L w ^ 2 ∂Q := by
  have hsq : 0 ≤ ∫ w, L w ^ 2 + A.indicator (fun _ => b^2) w -
      (2*b) * A.indicator L w ∂Q := by
    apply integral_nonneg
    intro w
    change 0 ≤ L w ^ 2 + A.indicator (fun _ => b^2) w - (2*b) * A.indicator L w
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw, indicator_of_mem hw]
      nlinarith [sq_nonneg (L w - b)]
    · rw [indicator_of_not_mem hw, indicator_of_not_mem hw]
      simpa using sq_nonneg (L w)
  have hs : Integrable (fun w => L w ^ 2 + A.indicator (fun _ => b^2) w) Q :=
    hi₂.add ((integrable_const _).indicator hA)
  rw [integral_sub hs ((hi.indicator hA).const_mul _),
    integral_add hi₂ ((integrable_const _).indicator hA), integral_indicator_const _ hA,
    smul_eq_mul, integral_const_mul, integral_indicator hA, ← hlaw _ hA] at hsq
  linarith

private theorem growth_cross (N : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (1+z)^N * (2 - N*z) ≤ 2 + N*z := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    by_cases hu : 2 ≤ ((n : ℝ)+1)*z
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hu)).trans
        (by positivity)
    have ha : 0 ≤ (n : ℝ) * z := by positivity
    have hstep : (2 + n*z) * (1+z) * (2 - ((n : ℝ)+1)*z) ≤
        (2 + ((n : ℝ)+1)*z) * (2 - n*z) := by
      nlinarith [show 0 ≤ z * ((n*z)^2 + 2*z + n*z*z) by positivity]
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 - n*z by linarith)
    calc
      _ = ((1+z)^n * (2 - n*z)) * (1+z) * (2 - ((n : ℝ)+1)*z) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+z))
        (sub_nonneg.mpr (le_of_not_ge hu))).trans hstep

private theorem large_event {p q C x : ℝ}
    (hp : p ≤ 1) (hq : 0 ≤ q) (hx : 1/2 ≤ x)
    (hc : C * (2-x) ≤ 2+x) (h : ∀ b : ℝ, 2*b*p - b^2*q ≤ C) :
    p - q ≤ Real.sqrt (x/2) := by
  let d := p - q
  have hd : d ≤ 1 := by unfold d; linarith
  have hr : 1/2 ≤ Real.sqrt (x/2) := Real.le_sqrt_of_sq_le (by linarith)
  by_cases hsmall : d ≤ 1/2
  · exact hsmall.trans hr
  have hpos : 0 < d := lt_trans (by norm_num) (lt_of_not_ge hsmall)
  have hC : 2 ≤ C := by unfold d at hsmall; linarith [h 2]
  have he : 2 * p - 1 ≤ C * q := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < C)
    nlinarith [h C]
  have ho : 1 ≤ C * (1-d) := by
    unfold d
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hp)]
  have hh : 2-x ≤ (2+x)*(1-d) := by
    by_cases h' : 2 ≤ x
    · exact (sub_nonpos.mpr h').trans
        (mul_nonneg (by linarith) (sub_nonneg.mpr hd))
    have h₁ := mul_le_mul_of_nonneg_left ho (by linarith : 0 ≤ 2-x)
    have h₂ := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hd)
    nlinarith
  apply Real.le_sqrt_of_sq_le
  change d^2 ≤ x/2
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 2-d)
  have hs : 0 ≤ d * (1 - d)^2 := mul_nonneg hpos.le (sq_nonneg _)
  calc
    _ = d - d * (1-d)^2 := by ring
    _ ≤ d := sub_le_self _ hs
    _ ≤ _ := by
      unfold d at hh ⊢
      linarith only [hh]


/-- Equation 'eq:producttv', with the exact factor 1/2 for all N. For Nχ ≤ 1/2 we
use Pearson tensorization. Otherwise an event with a large discrepancy must itself
force a large second moment of the product likelihood. -/
theorem product_tv_sq (N : ℕ) (L : Ω → ℝ) (hL : ∀ w, 0 ≤ L w)
    (hi : Integrable L Q) (hi₂ : Integrable (fun w => L w ^ 2) Q)
    (hlaw : ∀ A : Set Ω, MeasurableSet A → P.real A = ∫ w in A, L w ∂Q) :
    tv (Measure.pi (fun _ : Fin N => P)) (Measure.pi (fun _ : Fin N => Q)) ^ 2 ≤
      (N : ℝ) * (∫ w, (L w - 1) ^ 2 ∂Q) / 2 := by
  let R := Measure.pi (fun _ : Fin N => Q)
  let S := Measure.pi (fun _ : Fin N => P)
  let F := fun w : Fin N → Ω => ∏ i, L (w i)
  let z := ∫ w, (L w - 1) ^ 2 ∂Q
  have hz : 0 ≤ z := integral_nonneg (fun _ => sq_nonneg _)
  change tv S R ^ 2 ≤ N * z / 2
  rw [← Real.le_sqrt (tv_nonneg S R) (by positivity)]
  by_cases hsmall : N * z ≤ 1/2
  · exact product_tv N L hL hi hi₂ hlaw hsmall
  have hI : Integrable F R :=
    Testing.prod_integrable (X := fun _ : Fin N => Ω) (fun _ => Q) (fun _ => L) (fun _ => hi)
  have hI₂ : Integrable (fun w => F w ^ 2) R := by
    unfold F
    simp_rw [← Finset.prod_pow]
    exact Testing.prod_integrable (X := fun _ : Fin N => Ω) (fun _ => Q)
      (fun _ w => L w ^ 2) (fun _ => hi₂)
  have hprod (A : Set (Fin N → Ω)) (hA : MeasurableSet A) :
      S.real A = ∫ w in A, F w ∂R := product_likelihood N L hL hi hlaw A hA
  have hone := hlaw univ MeasurableSet.univ
  have hmean := hprod univ MeasurableSet.univ
  rw [measureReal_univ_eq_one, setIntegral_univ] at hone hmean
  have hfac : (∫ w, (F w - 1) ^ 2 ∂R) = (1 + z) ^ N - 1 :=
    product_pearson N L hi hi₂ hone.symm
  rw [(Testing.centered_second F hI hI₂ hmean.symm).2] at hfac
  have hsq : (∫ w, F w ^ 2 ∂R) = (1 + z) ^ N := by linarith only [hfac]
  have honeSide (A : Set (Fin N → Ω)) (hA : MeasurableSet A) :
      S.real A - R.real A ≤ Real.sqrt (N * z / 2) := by
    apply large_event measureReal_le_one measureReal_nonneg (le_of_not_ge hsmall)
      (growth_cross N hz)
    rw [← hsq]
    exact event_quadratic F hI hI₂ hprod hA
  unfold tv
  refine csSup_le ⟨_, univ, MeasurableSet.univ, rfl⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  refine abs_sub_le_iff.mpr ⟨honeSide A hA, ?_⟩
  have hc := honeSide Aᶜ hA.compl
  rw [measureReal_compl hA, measureReal_compl hA, measureReal_univ_eq_one,
    measureReal_univ_eq_one] at hc
  linarith

variable [CompactSpace T]
variable (law : Θ → Measure Ω) (target : Θ → T) [∀ θ, IsProbabilityMeasure (law θ)]

/-- The 95% two-point resolution threshold for a pair of single-observation laws.
The divergence is an actual integral. There is no quadrature claim. -/
theorem n45_iid (N : ℕ) (x y : Θ) (L : Ω → ℝ) (hL : ∀ w, 0 ≤ L w)
    (hi : Integrable L (law y)) (hi₂ : Integrable (fun w => L w ^ 2) (law y))
    (hlaw : ∀ A : Set Ω, MeasurableSet A → (law x).real A = ∫ w in A, L w ∂law y)
    (hχ : 0 < ∫ w, (L w - 1) ^ 2 ∂law y)
    (hn : (N : ℝ) ≤ (0.405 : ℝ) / (∫ w, (L w - 1) ^ 2 ∂law y)) :
    (0.45 : ℝ) * dist (target x) (target y) ≤
      diameterMinimax (fun θ => Measure.pi (fun _ : Fin N => law θ)) target 0.05 :=
  Path.n45 _ target x y hχ hn (product_tv_sq N L hL hi hi₂ hlaw)

variable [MeasurableSpace T] [BorelSpace T]

/-- Lower bounds for IID observations from a path of *one-observation* models. The
hypotheses on the small rectangle are the target separation and Pearson upper estimate
from Section 5, together with existence of a nonnegative square-integrable likelihood ratio. -/
theorem minimax_iid {m N : ℕ} {Δ γ A s₀ η₀ a c K α : ℝ}
    (hm : 0 < m) (hn : 0 < N) (hA : 1 ≤ A) (ha : 1 ≤ a*A)
    (hγ : 0 < γ) (hη : γ ≤ η₀ * A ^ m)
    (hΔ : Δ ≤ s₀ / (2*A)) (he : edge m N ≤ s₀ / (2*A))
    (hc : 0 < c) (hα : 0 ≤ α) (hhalf : α < 1/2)
    (hsmall : K / 2 * γ^2 ≤ ((1 - 2*α)/2)^2)
    (path : ∀ s η : ℝ, 0 < s → s ≤ s₀ → 0 < η → η ≤ η₀ → Δ ≤ a*s →
      ∃ (x y : Θ) (L : Ω → ℝ), c*s*η ≤ dist (target x) (target y) ∧
        (∀ w, 0 ≤ L w) ∧ Integrable L (law y) ∧ Integrable (fun w => L w ^ 2) (law y) ∧
        (∀ E : Set Ω, MeasurableSet E → (law x).real E = ∫ w in E, L w ∂law y) ∧
        (∫ w, (L w - 1) ^ 2 ∂law y) ≤ K * η^2 * s^(2*m)) :
    let sample := fun θ => Measure.pi (fun _ : Fin N => law θ)
    (c * γ / A^(m-1) / 4) * rate m N Δ ≤ pointMinimax sample target ∧
    (c * γ / A^(m-1) * ((1 - 2*α)/2)) * rate m N Δ ≤
      diameterMinimax sample target α := by
  intro sample
  apply Path.minimax_lower sample target hm (by exact_mod_cast hn) hA ha hγ hη
    hΔ he hc hα hhalf hsmall
  intro s η hs hs₀ hη' hη₀ hsep
  obtain ⟨x, y, L, hd, hL, hi, hi₂, hchange, hchi⟩ := path s η hs hs₀ hη' hη₀ hsep
  refine ⟨x, y, hd, (product_tv_sq N L hL hi hi₂ hchange).trans ?_⟩
  calc
    _ ≤ N * (K * η^2 * s^(2*m)) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hchi (by positivity)) (by norm_num)
    _ = _ := by ring

end Calibration.Product
