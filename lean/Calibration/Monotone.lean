import Calibration.Upper

/-!
# Monotonicity in sample size

Both minimax criteria in Section 2 allow measurable procedures on the full sample.
A larger sample can therefore simulate every smaller-sample procedure, including
its coverage at every parameter. Section 5 uses this fact before inverting the rates.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open Calibration.Testing

namespace Calibration.Monotone

variable {Ω Y Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Y]

/-- Retain the first n of the N observations. The map is independent of the parameter. -/
def first {n N : ℕ} (h : n ≤ N) (ω : Fin N → Ω) : Fin n → Ω :=
  fun i => ω (Fin.castLE h i)

theorem measurable_first {n N : ℕ} (h : n ≤ N) :
    Measurable (first (Ω := Ω) h) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (Fin.castLE h i))

/-- The retained sample has the original IID law at the smaller sample size. -/
theorem first_map (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ} (h : n ≤ N) :
    (Measure.pi (fun _ : Fin N => μ)).map (first h) = Measure.pi (fun _ : Fin n => μ) := by
  have hi := iIndepFun.precomp (Fin.castLE_injective h) (Upper.product_independent μ N)
  have he := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (Fin.castLE h i)).aemeasurable)).mp hi
  simp_rw [Upper.product_eval] at he
  exact he

theorem integral_first (μ : Measure Ω) [IsProbabilityMeasure μ] {n N : ℕ} (h : n ≤ N)
    (f : (Fin n → Ω) → ℝ) (hf : Measurable f) :
    (∫ ω, f (first h ω) ∂Measure.pi (fun _ : Fin N => μ)) =
      ∫ ω, f ω ∂Measure.pi (fun _ : Fin n => μ) := by
  rw [← first_map μ h, integral_map (measurable_first h).aemeasurable hf.aestronglyMeasurable]

variable (P : Θ → Measure Ω) (T : Θ → Y) [∀ θ, IsProbabilityMeasure (P θ)]

/-- Membership, diameter measurability and uniform coverage are preserved by discarding
observations. This also applies when Θ represents a restricted class. -/
theorem honest_first {α : ℝ} {n N : ℕ} (h : n ≤ N) {C : (Fin n → Ω) → Set Y}
    (hc : Honest (fun θ => Measure.pi (fun _ : Fin n => P θ)) T α C) :
    Honest (fun θ => Measure.pi (fun _ : Fin N => P θ)) T α (C ∘ first h) := by
  obtain ⟨hmem, hdiam, hcover⟩ := hc
  refine ⟨fun t => (hmem t).preimage (measurable_first h), hdiam.comp (measurable_first h), ?_⟩
  intro θ
  have hcov := hcover θ
  dsimp only at hcov
  rw [← first_map (P θ) h, map_measureReal_apply (measurable_first h) (hmem _)] at hcov
  exact hcov

/-- The minimax expected diameter of honest confidence regions is nonincreasing in N. -/
theorem diameter_antitone {α : ℝ} (hα : 0 ≤ α) :
    Antitone (fun N : ℕ => diameterMinimax
      (fun θ => Measure.pi (fun _ : Fin N => P θ)) T α) := by
  intro n N h
  haveI : Nonempty {C : (Fin n → Ω) → Set Y //
      Honest (fun θ => Measure.pi (fun _ : Fin n => P θ)) T α C} := by
    refine ⟨⟨fun _ => univ, ?_, measurable_const, ?_⟩⟩
    · intro t
      simp
    · intro θ
      simpa using hα
  unfold diameterMinimax
  apply le_ciInf
  rintro ⟨C, hC⟩
  apply ciInf_le_of_le _ ⟨C ∘ first h, honest_first P T h hC⟩
  · apply le_of_eq
    apply iSup_congr
    intro θ
    exact integral_first (P θ) h (fun ω => Metric.diam (C ω)) hC.2.1
  · refine ⟨0, ?_⟩
    rintro _ ⟨c, rfl⟩
    exact Real.iSup_nonneg fun _ => integral_nonneg fun _ => Metric.diam_nonneg

variable [MeasurableSpace Y] [BorelSpace Y] [Nonempty Θ]

/-- The minimax expected error of a measurable point estimate is nonincreasing in N. -/
theorem point_antitone :
    Antitone (fun N : ℕ => pointMinimax
      (fun θ => Measure.pi (fun _ : Fin N => P θ)) T) := by
  intro n N h
  obtain ⟨θ₀⟩ := (inferInstance : Nonempty Θ)
  haveI : Nonempty {est : (Fin n → Ω) → Y // Measurable est} :=
    ⟨⟨fun _ => T θ₀, measurable_const⟩⟩
  unfold pointMinimax
  apply le_ciInf
  rintro ⟨est, hest⟩
  apply ciInf_le_of_le _ ⟨est ∘ first h, hest.comp (measurable_first h)⟩
  · apply le_of_eq
    apply iSup_congr
    intro θ
    exact integral_first (P θ) h (fun ω => dist (est ω) (T θ))
      ((continuous_id.dist (continuous_const (y := T θ))).measurable.comp hest)
  · refine ⟨0, ?_⟩
    rintro _ ⟨c, rfl⟩
    exact Real.iSup_nonneg fun _ => integral_nonneg fun _ => dist_nonneg

end Calibration.Monotone
