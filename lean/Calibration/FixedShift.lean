import Calibration.Divergence
import Calibration.FixedGeometry
import Calibration.Realization
import Calibration.Endpoint

/-!
# Corollary 5.2 for any fixed perturbation

A straight segment between the two lists gives the derivative bounds.
Only its endpoints are used for moment matching. This construction has
no restriction on the magnitude of the polynomial shift.
-/
noncomputable section
namespace Calibration.Corollary
open Set MeasureTheory Directions Independent Targets Upper Filter
open Cancellation Divergence
open scoped RealInnerProductSpace Topology

variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] {k n : ℕ}
    {M : Model Θ Ω (k+1) n} {θ : Θ} {g : ℝ}
    {z : ℝ → (Fin (k+1) → ℝ) → Θ}

attribute [local instance] Divergence.probability

/-- Asymptotic statements use the untransformed laws. -/
def Fixed (B : BothBanks.Bank M) (z : ℝ → (Fin (k+1) → ℝ) → Θ)
    (h y : Fin (k+1) → ℝ) : Prop :=
  ∃ S l u L : ℝ, 0 < S ∧ 0 < l ∧ 0 < u ∧ 0 < L ∧
    (∀ s ∈ Ioc 0 S, Sharp B (z s h) (z s y) l u (s^(k+1))) ∧
    Tendsto (fun s => Pearson.div (M.law (z s h)) (M.law (z s y)) / s^(2*(k+1)))
      (𝓝[>] (0:ℝ)) (𝓝 L) ∧
    Tendsto (fun s => Pearson.div (M.law (z s y)) (M.law (z s h)) / s^(2*(k+1)))
      (𝓝[>] (0:ℝ)) (𝓝 L)

set_option maxHeartbeats 1800000 in
/-- No assumption on the roots of intermediate polynomials is needed. -/
theorem fixed (B : BothBanks.Bank M) (hpd : ∀ y, y ≠ 0 → 0 < ⟪y,M.cov θ y⟫)
    (hg : 0 < g) (hz : Realization.Path M θ g z) {h y : Fin (k+1) → ℝ} {η : ℝ}
    (hne : η ≠ 0) (hshift : rootPoly y = rootPoly h + Polynomial.C η) :
    Fixed B z h y := by
  let x := fun (b : ℝ) (i : Fin (k+1)) => (1-b) * h i + b * y i
  have x0 : x 0 = h := by ext i; simp [x]
  have x1 : x 1 = y := by ext i; simp [x]
  have hr : rootPoly (x 1) = rootPoly (x 0) + Polynomial.C η := by rw [x0,x1,hshift]
  have han (b : ℝ) (_ : b ∈ Icc (0:ℝ) 1) (i : Fin (k+1)) :
      AnalyticAt ℝ (fun t => x t i) b :=
    ((analyticAt_const.sub analyticAt_id).mul analyticAt_const).add
      (analyticAt_id.mul analyticAt_const)
  obtain ⟨S,c,_,hS,hc,_,geom⟩ := (FixedGeometry.shifted M.hn hg hne hshift).2
  obtain ⟨T,hT,hTS,R,hdens⟩ := Realization.density M θ hpd hz x hS han
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hf (s : ℝ) (hs : s ∈ Ioc 0 T) :
      Likelihood.Density ((M.law (z s h)).map R.e) (R.f s 0) := by
    simpa only [x0] using hdens s hs 0 h0
  have hq (s : ℝ) (hs : s ∈ Ioc 0 T) :
      Likelihood.Density ((M.law (z s y)).map R.e) (R.f s 1) := by
    simpa only [x1] using hdens s hs 1 h1
  have hd (s : ℝ) (hs : s ∈ Ioc 0 T) :
      c*s ≤ dist (factorMultiset (M.D (z s h))) (factorMultiset (M.D (z s y))) := by
    rw [(hz s h).1,(hz s y).1]
    exact (geom s ⟨hs.1,hs.2.trans hTS⟩).factors.1
  have hC := B.hC
  have hl : 0 < (c/B.C)^(k+1) := by positivity
  have hnorm (s : ℝ) (hs : s ∈ Ioc 0 T) :
      Integrable (R.f s 1) ∧ (∫ w, R.f s 1 w) = 1 := by
    haveI : IsProbabilityMeasure ((M.law (z s y)).map R.e) :=
      isProbabilityMeasure_map R.e.measurable.aemeasurable
    exact ⟨(hq s hs).integrable,by simpa using ((hq s hs).integral (fun _ => 1)).symm⟩
  obtain ⟨L,hL,hL₁,hL₂⟩ := Endpoint.limit R zero_lt_one hT le_rfl hr hl hnorm
    (fun s hs => FixedGeometry.witness M.law B.u B.hu hC hc hs.1 B.inv
      (z s h) (z s y) (hd s hs) R.e (hf s hs) (hq s hs))
  let K := max 1 (pearsonConstant (Vec n) R.A R.B R.d)
  have hK : 0 < K := lt_max_of_lt_left zero_lt_one
  refine ⟨T,_,Real.sqrt K,L,hT,hl,by positivity,hL,?_,?_,?_⟩
  · intro s hs
    obtain ⟨hp₁,hp₂⟩ := Endpoint.upper R hT h1 hr s hs
    have hle : pearsonConstant (Vec n) R.A R.B R.d * 1^2 * s^(2*(k+1)) ≤
        K * (s^(k+1))^2 := by
      rw [one_pow,mul_one,Nat.mul_comm 2 (k+1),pow_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    exact compare B hl (pow_nonneg hs.1.le _) hK.le
      (FixedGeometry.lower_feature M.law B.u hC hc hs.1 B.inv _ _ (hd s hs))
      R.e (hf s hs) (hq s hs) ⟨hp₁.1,hp₁.2.trans hle⟩ ⟨hp₂.1,hp₂.2.trans hle⟩
  · apply hL₁.congr'
    filter_upwards [Ioc_mem_nhdsGT hT] with s hs
    rw [Pearson.eq R.e (hf s hs) (hq s hs) (Endpoint.upper R hT h1 hr s hs).1.1]
  · apply hL₂.congr'
    filter_upwards [Ioc_mem_nhdsGT hT] with s hs
    rw [Pearson.eq R.e (hq s hs) (hf s hs) (Endpoint.upper R hT h1 hr s hs).2.1]

end Calibration.Corollary
