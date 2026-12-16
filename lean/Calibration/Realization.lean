import Calibration.Full

/-!
# Angular families at a prescribed model parameter

The same function selects parameter representatives for all scales and
angular lists. This keeps the law at a given pair of endpoints identical
across applications of the analytic bounds, including changes of sign and
the auxiliary interpolation for a fixed perturbation.
-/
noncomputable section
namespace Calibration.Realization
open MeasureTheory Set Directions Independent
open scoped RealInnerProductSpace
variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] {n k : ℕ}

/-- Path representatives preserve the probability and covariance of θ. -/
def Path (M : Model Θ Ω (k+1) n) (θ : Θ) (g : ℝ)
    (z : ℝ → (Fin (k+1) → ℝ) → Θ) : Prop :=
  ∀ s h, M.D (z s h) = Angles.path M.hn g s h ∧
    M.p (z s h) = M.p θ ∧ M.cov (z s h) = M.cov θ

theorem exists_path (M : Model Θ Ω (k+1) n) (hfull : Full.Unrestricted M)
    (θ : Θ) {g : ℝ} (hg : g ∈ Icc M.g M.G) : ∃ z, Path M θ g z := by
  have hr (s : ℝ) (h : Fin (k+1) → ℝ) :
      ∃ y, M.D y = Angles.path M.hn g s h ∧ M.p y = M.p θ ∧ M.cov y = M.cov θ := by
    apply hfull θ
    intro i
    rw [Angles.path_gain M.hn (M.hg.trans_le hg.1)]
    exact hg
  choose z hz using hr
  exact ⟨z,hz⟩

/-- A common positive scale interval for the whole analytic family,
with a density identity for each prescribed representative. -/
theorem density (M : Model Θ Ω (k+1) n) (θ : Θ)
    (hpd : ∀ y, y ≠ 0 → 0 < ⟪y,M.cov θ y⟫)
    {g : ℝ} {z : ℝ → (Fin (k+1) → ℝ) → Θ} (hz : Path M θ g z)
    (x : ℝ → Fin (k+1) → ℝ) {S H : ℝ} (hS : 0 < S)
    (han : ∀ b ∈ Icc 0 H, ∀ i, AnalyticAt ℝ (fun t => x t i) b) :
    ∃ T : ℝ, 0 < T ∧ T ≤ S ∧ ∃ R : AngularLower.DensityInput (Vec n) M.law M.D M.hn g x T H,
      ∀ s ∈ Ioc 0 T, ∀ b ∈ Icc 0 H,
        Likelihood.Density ((M.law (z s (x b))).map R.e) (R.f s b) :=
  Full.chart M θ hpd (z := z) hz x hS han

end Calibration.Realization
