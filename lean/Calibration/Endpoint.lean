import Calibration.AngularLower

/-!
# Pearson bounds and a common limit from a smooth path between two root lists

The interpolation parameter b and the shift η of the polynomial are independent.
Only the two endpoints satisfy the polynomial identity. This permits reflected
root branches as well as straight line segments between arbitrary root lists.
-/

noncomputable section
namespace Calibration.Endpoint

open MeasureTheory Filter Set Directions AngularLower Cancellation
open scoped Topology

variable {Θ Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k n : ℕ} {law : Θ → Measure Ω} {D : Θ → Fin (k+1) → Vec n}
    {hn : 2 ≤ n} {g S H T b η c : ℝ} {x : ℝ → Fin (k+1) → ℝ}
    (M : DensityInput E law D hn g x S H)

/-- The scale derivatives agree through order m−1. -/
theorem matching (hS : 0 < S) (hb : b ∈ Icc 0 H)
    (hroot : rootPoly (x b) = rootPoly (x 0) + Polynomial.C η)
    (z : E) (j : ℕ) (hj : j < k + 1) :
    iteratedDerivWithin j (fun s => M.f s b z) (Icc 0 S) 0 =
      iteratedDerivWithin j (fun s => M.f s 0 z) (Icc 0 S) 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr (hb.1.trans hb.2)
  have hinv := angular_fourier_transfer hS M.hp M.hp' M.hopen M.hsub
    M.u M.v M.r x M.W M.f M.hinv M.hmeas M.henv
  rw [hinv z b hb j hj, hinv z 0 h0 j hj]
  have same : frequencyDerivative (x b) M.p g M.u M.v M.r j =
      frequencyDerivative (x 0) M.p g M.u M.v M.r j :=
    funext fun t => (characteristic_match hroot hj M.hp M.hp' g (M.u t) (M.v t) (M.r t)).symm
  rw [same]

/-- Both directions have a single upper constant, uniform in b and s. -/
theorem upper (hS : 0 < S) (hb : b ∈ Icc 0 H)
    (hroot : rootPoly (x b) = rootPoly (x 0) + Polynomial.C η)
    (s : ℝ) (hs : s ∈ Ioc 0 S) :
    PearsonAtMost (M.f s 0) (M.f s b) (pearsonConstant E M.A M.B M.d * b^2 * s^(2*(k+1))) ∧
    PearsonAtMost (M.f s b) (M.f s 0) (pearsonConstant E M.A M.B M.d * b^2 * s^(2*(k+1))) := by
  have h0 : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr (hb.1.trans hb.2)
  have hseg : uIcc 0 b ⊆ Icc 0 H := by
    rw [uIcc_of_le hb.1]
    exact Icc_subset_Icc_right hb.2
  have gap (z : E) : |M.f s b z - M.f s 0 z| ≤
      M.A * (1 + ‖z‖ ^ M.d) * Real.exp (-2 * ‖z‖ ^ 2 / 5) * |b| * s ^ (k+1) := by
    have hA := M.hA
    exact reversed_mixed_bound hS hs (by positivity) (fun u r => M.f r u z)
      (fun u hu => M.hsmooth z u (hseg hu)) (matching M hS hb hroot z)
      (fun v hv u hu => M.hdiff z v hv u (hseg hu))
      (fun v hv u hu => M.hbound z v hv u (hseg hu))
  constructor
  · exact pearson_bound M.hB (M.hdens s hs 0 h0) (M.hdens s hs b hb)
      (M.hfloor s hs b hb) (fun z => (abs_sub_comm _ _).le.trans (gap z))
  · exact pearson_bound M.hB (M.hdens s hs b hb) (M.hdens s hs 0 h0)
      (M.hfloor s hs 0 h0) gap

/-- The common collapsed density is positive by continuity of the all-active lower bound. -/
theorem collapse (hS : 0 < S) (hb : b ∈ Icc 0 H)
    (hroot : rootPoly (x b) = rootPoly (x 0) + Polynomial.C η) (z : E) :
    0 < M.f 0 0 z ∧
    Tendsto (fun s => M.f s 0 z) (𝓝[>] (0:ℝ)) (𝓝 (M.f 0 0 z)) ∧
    Tendsto (fun s => M.f s b z) (𝓝[>] (0:ℝ)) (𝓝 (M.f 0 0 z)) := by
  have h0 : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr (hb.1.trans hb.2)
  have hright : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 S] (0 : ℝ) := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT hS]
    exact nhdsWithin_mono _ Ioc_subset_Icc_self
  have lim (u : ℝ) (hu : u ∈ Icc 0 H) :
      Tendsto (fun s => M.f s u z) (𝓝[>] (0:ℝ)) (𝓝 (M.f 0 u z)) :=
    ((M.hsmooth z u hu).continuousOn.continuousWithinAt (left_mem_Icc.mpr hS.le)).tendsto.mono_left
      hright
  have heq : M.f 0 b z = M.f 0 0 z := by
    simpa only [iteratedDerivWithin_zero] using matching M hS hb hroot z 0 (Nat.succ_pos k)
  refine ⟨?_,lim 0 h0,heq ▸ lim b hb⟩
  apply lt_of_lt_of_le (mul_pos M.hB (Real.exp_pos (-2 * ‖z‖^2 / 3)))
  apply ge_of_tendsto (lim 0 h0)
  filter_upwards [Ioc_mem_nhdsGT hS] with s hs using M.hfloor s hs 0 h0 z

private theorem restrict_deriv {F : ℝ → ℝ} (hT : 0 < T) (hle : T ≤ S)
    (hF : ContDiffOn ℝ (k + 1) F (Icc 0 S)) {j : ℕ} (hj : j ≤ k+1)
    {v : ℝ} (hv : v ∈ Icc 0 T) :
    iteratedDerivWithin j F (Icc 0 T) v = iteratedDerivWithin j F (Icc 0 S) v := by
  have hle' : (j : WithTop ℕ∞) ≤ k + 1 := by exact_mod_cast hj
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_subset (Icc_subset_Icc_right hle) (uniqueDiffOn_Icc hT)
    (uniqueDiffOn_Icc (hT.trans_le hle)) (hF.of_le hle') hv]

set_option maxHeartbeats 800000 in
/-- For a fixed shift the normalized Pearson divergences converge to one
strictly positive finite value. The scale cutoff T used by the feature
witness may be smaller than the interval of smoothness. -/
theorem limit (hH : 0 < H) (hT : 0 < T) (hle : T ≤ S)
    (hroot : rootPoly (x H) = rootPoly (x 0) + Polynomial.C η) (hc : 0 < c)
    (hnorm : ∀ s ∈ Ioc 0 T, Integrable (M.f s H) ∧ (∫ z, M.f s H z) = 1)
    (hfeature : ∀ s ∈ Ioc 0 T, ∃ φ : E → ℝ, (∀ z, |φ z| ≤ 1) ∧
      Integrable (fun z => (M.f s 0 z - M.f s H z) * φ z) ∧
      c * s ^ (k + 1) ≤ |∫ z, (M.f s 0 z - M.f s H z) * φ z|) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun s => Information.chi (M.f s 0) (M.f s H) / s ^ (2 * (k + 1)))
        (𝓝[>] (0:ℝ)) (𝓝 L) ∧
      Tendsto (fun s => Information.chi (M.f s H) (M.f s 0) / s ^ (2 * (k + 1)))
        (𝓝[>] (0:ℝ)) (𝓝 L) := by
  have hS := hT.trans_le hle
  have h0 : (0:ℝ) ∈ Icc 0 H := left_mem_Icc.mpr hH.le
  have h₁ : H ∈ Icc 0 H := right_mem_Icc.mpr hH.le
  have hseg : Ioc 0 T ⊆ Ioc 0 S := Ioc_subset_Ioc_right hle
  have hsub : Icc 0 T ⊆ Icc 0 S := Icc_subset_Icc_right hle
  let diff := fun z r => M.f r 0 z - M.f r H z
  have hsmooth (z : E) : ContDiffOn ℝ (k + 1) (diff z) (Icc 0 S) :=
    (M.hsmooth z 0 h0).sub (M.hsmooth z H h₁)
  have hderiv (z : E) (j : ℕ) (hj : j ≤ k+1) (v : ℝ) (hv : v ∈ Icc 0 T) :
      iteratedDerivWithin j (diff z) (Icc 0 T) v =
        iteratedDerivWithin j (fun r => M.f r 0 z) (Icc 0 S) v -
        iteratedDerivWithin j (fun r => M.f r H z) (Icc 0 S) v := by
    have hle' : (j : WithTop ℕ∞) ≤ k+1 := by exact_mod_cast hj
    rw [restrict_deriv hT hle (hsmooth z) hj hv]
    exact iteratedDerivWithin_sub (hsub hv) (uniqueDiffOn_Icc hS)
      ((M.hsmooth z 0 h0).of_le hle' v (hsub hv)) ((M.hsmooth z H h₁).of_le hle' v (hsub hv))
  have hlim := collapse M hS h₁ hroot
  refine fixed_pearson_limit (m := k) (d := M.d) hT (mul_nonneg M.hA hH.le) M.hB hc
    (fun s => M.f s 0) (fun s => M.f s H) (M.f 0 0)
    (fun s hs => ⟨M.hdens s (hseg hs) 0 h0, M.hdens s (hseg hs) H h₁⟩)
    hnorm (fun z => (hsmooth z).mono hsub) ?_ ?_
    (fun s hs z => le_min (M.hfloor s (hseg hs) 0 h0 z) (M.hfloor s (hseg hs) H h₁ z))
    (fun z => (hlim z).1) (fun z => (hlim z).2) hfeature
  · intro z j hj
    change iteratedDerivWithin j (diff z) (Icc 0 T) 0 = 0
    rw [hderiv z j hj.le 0 (left_mem_Icc.mpr hT.le), matching M hS h₁ hroot z j hj, sub_self]
  · intro z v hv
    change ‖iteratedDerivWithin (k+1) (diff z) (Icc 0 T) v‖ ≤ _
    rw [hderiv z (k+1) le_rfl v hv]
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (M.hdiff z v (hsub hv))
      (M.hbound z v (hsub hv)) (convex_Icc _ _) h₁ h0
    rw [zero_sub, norm_neg, Real.norm_eq_abs H, abs_of_pos hH] at h
    exact h.trans_eq (by ring)

end Calibration.Endpoint
