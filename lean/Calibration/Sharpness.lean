import Calibration.Information

/-!
# Optimal inverse exponent under total variation and bounded features

A pair of paths with target distance bounded below by a multiple of s and
total variation bounded above by a multiple of s^m rules out every larger
Hölder exponent, even for another fixed bounded feature bank.
-/
noncomputable section
namespace Calibration.Sharpness
open MeasureTheory Set Filter Testing Upper Product
open scoped Topology

variable {Ω Θ Y J : Type*} [MeasurableSpace Ω] [MetricSpace Y] [Fintype J]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    {m : ℕ} {S c C β B : ℝ}

/-- Any cosine inverse gives a full-law inverse with an explicit constant. -/
theorem tv_inverse (u : J → Ω → ℝ) (hu : ∀ j, Measurable (u j))
    {T : Θ → Y} {gap : Θ → ℝ} (hC : 0 < C)
    (hi : Inverse (population P (cosine u)) T gap m C) (x y : Θ) :
    dist (T x) (T y) ≤ C * (2:ℝ)^(1/(m:ℝ)) * tv (P x) (P y)^(1/(m:ℝ)) := by
  have hd := Information.feature_distance P (cosine u)
    (fun j => Real.continuous_cos.measurable.comp (hu j))
    (fun _ _ => Real.abs_cos_le_one _) x y
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (tv_nonneg _ _)]
  exact (hi.holder x y).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hd (by positivity)) hC.le)

/-- A common bound can be chosen arbitrarily large. The maximum with one
also covers a collection of identically zero functions. -/
theorem bounded_features (φ : J → Ω → ℝ) (hφ : ∀ j, Measurable (φ j))
    (hb : ∀ j w, |φ j w| ≤ B) (x y : Θ) :
    dist (population P φ x) (population P φ y) ≤ 2 * max 1 B * tv (P x) (P y) := by
  let A := max 1 B
  have ha : 0 < A := lt_max_of_lt_left zero_lt_one
  refine (dist_pi_le_iff (mul_nonneg (mul_nonneg (by norm_num) ha.le) (tv_nonneg _ _))).mpr ?_
  intro j
  have h := feature_le_twice_tv (P x) (P y) (fun w => φ j w / A) ((hφ j).div_const _) (by
    intro w
    rw [abs_div,abs_of_pos ha,div_le_iff₀ ha,one_mul]
    exact (hb j w).trans (le_max_right _ _))
  rw [integral_div,integral_div,← sub_div,abs_div,abs_of_pos ha,div_le_iff₀ ha] at h
  rw [Real.dist_eq]
  exact h.trans_eq (by unfold A; ring)

variable (T : Θ → Y) (i j : ℝ → Θ)

/-- A counterexample to any candidate uniform bound with β > 1/m. -/
theorem tv_optimal (hm : 0 < m) (hS : 0 < S) (hc : 0 < c) (hC : 0 < C)
    (hpath : ∀ s ∈ Ioc 0 S, c*s ≤ dist (T (i s)) (T (j s)) ∧
      tv (P (i s)) (P (j s)) ≤ C*s^m)
    (hβ : 1 / (m:ℝ) < β) (K : ℝ) :
    ∃ x y, K * tv (P x) (P y)^β < dist (T x) (T y) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hβ' : 0 < β := lt_trans (by positivity) hβ
  have e : 0 < (m:ℝ) * β - 1 := sub_pos.mpr ((div_lt_iff₀' hm').mp hβ)
  have ht : Tendsto (fun s : ℝ => max K 0 * C^β * s^((m:ℝ)*β-1))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_rpow_const e.le).continuousAt (x := 0)
    simpa only [Real.zero_rpow e.ne',mul_zero] using
      ((h.tendsto.mono_left nhdsWithin_le_nhds).const_mul (max K 0 * C^β) :
        Tendsto _ (𝓝[>] (0:ℝ)) _)
  obtain ⟨s,hs,hsmall⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hS)).and
    (ht.eventually (gt_mem_nhds hc))).exists
  obtain ⟨hlo,hhi⟩ := hpath s hs
  have hv := tv_nonneg (P (i s)) (P (j s))
  have hs' := hs.1
  refine ⟨i s,j s,lt_of_lt_of_le ?_ hlo⟩
  calc
    _ ≤ max K 0 * (C*s^m)^β :=
      mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow hv hhi hβ'.le)
        (Real.rpow_nonneg hv _) (le_max_right _ _)
    _ = max K 0 * C^β * s^((m:ℝ)*β-1) * s := by
      have hfac := Real.rpow_add hs' ((m:ℝ)*β-1) 1
      rw [sub_add_cancel, Real.rpow_one] at hfac
      rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_natCast_mul hs'.le,
        ← mul_assoc, mul_assoc (max K 0 * C^β), hfac]
    _ < c * s := mul_lt_mul_of_pos_right hsmall hs'

/-- No finite bank of bounded measurable features improves the exponent. -/
theorem features_optimal (hm : 0 < m) (hS : 0 < S) (hc : 0 < c) (hC : 0 < C)
    (hpath : ∀ s ∈ Ioc 0 S, c*s ≤ dist (T (i s)) (T (j s)) ∧
      tv (P (i s)) (P (j s)) ≤ C*s^m)
    (hβ : 1 / (m:ℝ) < β) (K : ℝ) (φ : J → Ω → ℝ)
    (hφ : ∀ j, Measurable (φ j)) (hb : ∀ j w, |φ j w| ≤ B) :
    ∃ x y, K * dist (population P φ x) (population P φ y)^β < dist (T x) (T y) := by
  have hβ' : 0 < β := lt_trans (by positivity) hβ
  have ha : 0 < max 1 B := lt_max_of_lt_left zero_lt_one
  obtain ⟨x,y,hxy⟩ := tv_optimal P T i j hm hS hc hC hpath hβ (max K 0 * (2 * max 1 B)^β)
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (tv_nonneg _ _)] at hxy
  exact ⟨x,y,lt_of_le_of_lt (mul_le_mul (le_max_left _ _)
    (Real.rpow_le_rpow dist_nonneg (bounded_features P φ hφ hb x y) hβ'.le)
    (Real.rpow_nonneg dist_nonneg _) (le_max_right _ _)) hxy⟩

omit [MeasurableSpace Ω] in
/-- For a finite index type, coordinatewise boundedness suffices, even
when the individual bounds were not chosen uniformly. -/
theorem uniform_bound (φ : J → Ω → ℝ) (hb : ∀ j, ∃ R, ∀ w, |φ j w| ≤ R) :
    ∃ B, ∀ j w, |φ j w| ≤ B := by
  have he : ∀ᶠ B : ℝ in atTop, ∀ j w, |φ j w| ≤ B := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨R,hR⟩ := hb j
    exact (eventually_ge_atTop R).mono fun _ h w => (hR w).trans h
  exact he.exists

end Calibration.Sharpness
