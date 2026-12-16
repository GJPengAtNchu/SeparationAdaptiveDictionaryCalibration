import Calibration.Corollary
import Calibration.Sharpness

/-!
# Sharpness of the full-law and bounded-feature inverse moduli

Section 7 uses a single fixed nonzero perturbation from Corollary 5.2.
The bounds hold for all four target distances. Every exponent larger
than 1/m fails, whatever finite list of bounded measurements is chosen.
-/
noncomputable section
namespace Calibration.Optimality
open Set MeasureTheory Directions Independent Testing Upper Targets Support

variable {Θ Ω Y J : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] [CompactSpace Θ]
    [MetricSpace Y] [Fintype J] {k n : ℕ} (M : Model Θ Ω (k+1) n)

attribute [local instance] Divergence.probability

omit [CompactSpace Θ] in
/-- The inverse estimate for any target covered by the measured bank. -/
theorem holder {T : Θ → Y} {c : ℝ} {t : Fin (Bank.count (k+1) n) → ℝ}
    (h : Bank.Holds M c t T) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j, dist (T i) (T j) ≤
      C * tv (M.law i) (M.law j) ^ (1/((k+1:ℕ):ℝ)) := by
  obtain ⟨C,hC,hi,_⟩ := h
  have he (i j : Θ) := Information.feature_distance M.law
    (cosine (AnyRow.phase n (m:=k+1) c t))
    (fun j => Real.continuous_cos.measurable.comp (AnyRow.phase_measurable n c t j))
    (fun _ _ => Real.abs_cos_le_one _) i j
  let a := 1/((k+1:ℕ):ℝ)
  refine ⟨(C+1) * (2:ℝ)^a,by positivity,?_⟩
  intro i j
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Product.tv_nonneg _ _)]
  exact (hi.holder i j).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow dist_nonneg (he i j) (by positivity))
      (by positivity) (by positivity))

/-- Failure of any larger exponent under the original model assumptions. -/
theorem sharp (hfull : Full.Unrestricted M) (hnoise : Full.PositiveNoise M)
    (T : Θ → Y) (hf : AngularLower.Four M.D T)
    {β : ℝ} (hβ : 1 / ((k+1:ℕ):ℝ) < β) (K : ℝ)
    (φ : J → Vec n → ℝ) (hφ : ∀ j, Measurable (φ j))
    (hb : ∀ j, ∃ R, ∀ w, |φ j w| ≤ R) :
    (∃ i j, K * tv (M.law i) (M.law j)^β < dist (T i) (T j)) ∧
    (∃ i j, K * dist (population M.law φ i) (population M.law φ j)^β < dist (T i) (T j)) := by
  obtain ⟨θ,hpd⟩ := hnoise
  letI : Nonempty Θ := ⟨θ⟩
  have hg : M.g ∈ Icc M.g M.G :=
    ⟨le_rfl,(M.gains θ 0).1.trans (M.gains θ 0).2⟩
  let h := fun i : Fin (k+1) => (i.val : ℝ) + 1
  obtain ⟨z,_,⟨x,S,H,_,_,c,_,U,_,hS,hH,_,_,hc,_,hU,hrect⟩,_⟩ :=
    Corollary.sharpchi M hfull θ hpd hg h (positive_nodes _).1
  let i := fun s => z s h
  let j := fun s => z s (x H)
  have hpath (s : ℝ) (hs : s ∈ Ioc 0 S) :
      c * H * s ≤ dist (T (i s)) (T (j s)) ∧
      tv (M.law (i s)) (M.law (j s)) ≤ Real.sqrt U * H * s^(k+1) := by
    obtain ⟨geom,all⟩ := (hrect H (abs_of_pos hH).le).2.2 s hs
    constructor
    · rw [mul_right_comm c H,← abs_of_pos hH]
      have he := hf (i s) (j s)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with e|e|e|e
      · rw [e]; exact geom.factors.1
      · rw [e]; exact geom.rays.1
      · rw [e]; exact geom.factorSupport.1
      · rw [e]; exact geom.raySupport.1
    · have hi := (all (BothBanks.standard M)).1.variation.2
      rw [abs_of_pos hH,← mul_assoc] at hi
      have := hs.1
      exact hi.trans (div_le_self (by positivity) (by norm_num))
  obtain ⟨_,hb'⟩ := Sharpness.uniform_bound φ hb
  have hc' := mul_pos hc hH
  have hu' := mul_pos (Real.sqrt_pos.mpr hU) hH
  exact ⟨Sharpness.tv_optimal M.law T i j (Nat.succ_pos k) hS hc' hu' hpath hβ K,
    Sharpness.features_optimal M.law T i j (Nat.succ_pos k) hS hc' hu' hpath hβ K φ hφ hb'⟩

end Calibration.Optimality
