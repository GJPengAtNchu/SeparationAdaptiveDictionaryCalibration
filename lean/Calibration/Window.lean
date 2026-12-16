import Calibration.Smooth
import Calibration.Factor

/-!
# A common angular window for both density inequalities

In whitened coordinates all components share positive noise and the
all-active covariance at the collision is the identity. Compactness
supplies simultaneous spectral and normalization bounds along the path.
-/

noncomputable section
namespace Calibration.Window

open Set Directions Spectral
open scoped RealInnerProductSpace

variable {m n : ℕ} {p H S₀ : ℝ}

theorem covariance_symm (N : Vec n →L[ℝ] Vec n)
    (hsy : ∀ z y, ⟪z,N y⟫ = ⟪N z,y⟫)
    (d : Fin m → Vec n) (i : Finset (Fin m)) (z y : Vec n) :
    ⟪z,covariance N d i y⟫ = ⟪covariance N d i z,y⟫ := by
  simp only [covariance, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    inner_add_right, inner_add_left, inner_sum, sum_inner, hsy, ContinuousLinearMap.smulRight_apply,
    innerSL_apply, real_inner_smul_right, real_inner_smul_left]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [real_inner_comm z (d j), mul_comm]

theorem spectral_window (N : Vec n →L[ℝ] Vec n)
    (hN : ∀ z, z ≠ 0 → 0 < ⟪z,N z⟫)
    (u v : Vec n) (x : ℝ → Fin m → ℝ)
    (hx : ∀ i, ContinuousOn (fun b => x b i) (Icc 0 H))
    (hid : covariance N (fun _ : Fin m => u) Finset.univ = ContinuousLinearMap.id ℝ (Vec n)) :
    ∃ S c : ℝ, 0 < S ∧ 0 < c ∧ ∀ s ∈ Icc 0 S, ∀ b ∈ Icc 0 H,
      let M := covariance N (angular u v x s b)
      (0 < (M Finset.univ).det ∧ (M Finset.univ).det ≤ 2) ∧
      ∀ z, (∀ i, c * ‖z‖^2 ≤ ⟪z,M i z⟫ ∧ ⟪z,M i z⟫ ≤ 5/4 * ‖z‖^2) ∧
        3/4 * ‖z‖^2 ≤ ⟪z,M Finset.univ z⟫ := by
  letI : TopologicalSpace (Finset (Fin m)) := ⊥
  letI : DiscreteTopology (Finset (Fin m)) := ⟨rfl⟩
  let M := fun (s : ℝ) (b : Icc (0:ℝ) H) => covariance N (angular u v x s b.val)
  have hc (i : Finset (Fin m)) : Continuous (fun a : ℝ × Icc (0:ℝ) H => M a.1 a.2 i) := by
    apply covariance_continuous N (d := fun a : ℝ × Icc (0:ℝ) H => angular u v x a.1 a.2.val)
    intro j
    have hθ : Continuous (fun a : ℝ × Icc (0:ℝ) H => a.1 * x a.2.val j) :=
      continuous_fst.mul ((continuousOn_iff_continuous_restrict.mp (hx j)).comp continuous_snd)
    exact ((Real.continuous_cos.comp hθ).smul continuous_const).add
      ((Real.continuous_sin.comp hθ).smul continuous_const)
  have hmc : Continuous (fun a : ℝ × Icc (0:ℝ) H × Finset (Fin m) =>
      M a.1 a.2.1 a.2.2) := by
    refine continuous_iff_continuousAt.mpr (fun y => ?_)
    apply ((hc y.2.2).comp (continuous_fst.prodMk continuous_snd.fst)).continuousAt.congr_of_eventuallyEq
    have hpr : ContinuousAt (fun a : ℝ × Icc (0:ℝ) H × Finset (Fin m) => a.2.2) y :=
      continuous_snd.snd.continuousAt
    filter_upwards [hpr.preimage_mem_nhds
      ((isOpen_discrete {y.2.2}).mem_nhds (mem_singleton _))] with a ha
    change a.2.2 = y.2.2 at ha
    exact congrArg (M a.1 a.2.1) ha
  have hi (b : Icc (0:ℝ) H) : M 0 b Finset.univ = ContinuousLinearMap.id ℝ (Vec n) := by
    have heq : angular u v x 0 b.val = fun _ => u := by ext; simp [angular]
    unfold M
    rw [heq, hid]
  have hpos (b : Icc (0:ℝ) H) (i : Finset (Fin m)) (z : Vec n) (hz : z ≠ 0) :
      0 < ⟪z,M 0 b i z⟫ := by
    unfold M
    rw [covariance_form]
    exact add_pos_of_pos_of_nonneg (hN z hz) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hupper (b : Icc (0:ℝ) H) (i : Finset (Fin m)) (z : Vec n) :
      ⟪z,M 0 b i z⟫ ≤ ‖z‖^2 := by
    have heq := congrArg (fun A : Vec n →L[ℝ] Vec n => ⟪z,A z⟫) (hi b)
    change ⟪z,M 0 b Finset.univ z⟫ = ⟪z,z⟫ at heq
    unfold M at heq ⊢
    rw [covariance_form, real_inner_self_eq_norm_sq] at heq
    rw [covariance_form, ← heq]
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _))
  obtain ⟨S,c,hS,hd,h⟩ := common M Finset.univ hmc hpos hupper hi
  obtain ⟨S',hS',h'⟩ := det_window (fun s b => M s b Finset.univ) (hc _) hi
  refine ⟨min S S', c, by positivity, hd, fun s hs b hb => ?_⟩
  have hs' : |s| ≤ min S S' := by rw [abs_of_nonneg hs.1]; exact hs.2
  exact ⟨h' s (le_min_iff.mp hs').2 ⟨b,hb⟩, h s (le_min_iff.mp hs').1 ⟨b,hb⟩⟩

theorem covariance_pos (N : Vec n →L[ℝ] Vec n) (hN : ∀ z, z ≠ 0 → 0 < ⟪z,N z⟫)
    (d : Fin m → Vec n) (i : Finset (Fin m)) (z : Vec n) (hz : z ≠ 0) :
    0 < ⟪z,covariance N d i z⟫ := by
  rw [covariance_form]
  exact add_pos_of_pos_of_nonneg (hN z hz) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Strict positivity holds for all components and all angles. -/
theorem det_pos (N : Vec n →L[ℝ] Vec n) (hN : ∀ z, z ≠ 0 → 0 < ⟪z,N z⟫)
    (hsy : ∀ z y, ⟪z,N y⟫ = ⟪N z,y⟫) (d : Fin m → Vec n) (i : Finset (Fin m)) :
    0 < (covariance N d i).det := by
  apply Factor.det_pos _ _ (covariance_pos N hN d i)
  intro z y
  rw [covariance_symm N hsy d i, real_inner_comm y (covariance N d i z)]

/-- A single small interval supplies all half-precision and normalization
inequalities used by Bridge.density, uniformly over the root family. -/
theorem bounds (hp : 0 < p) (hp' : p < 1) (hS₀ : 0 < S₀)
    (N : Vec n →L[ℝ] Vec n) (hN : ∀ z, z ≠ 0 → 0 < ⟪z,N z⟫)
    (hsy : ∀ z y, ⟪z,N y⟫ = ⟪N z,y⟫)
    (u v : Vec n) (x : ℝ → Fin m → ℝ)
    (hx : ∀ i, ContinuousOn (fun b => x b i) (Icc 0 H))
    (hid : covariance N (fun _ : Fin m => u) Finset.univ = ContinuousLinearMap.id ℝ (Vec n)) :
    ∃ S l : ℝ, 0 < S ∧ S ≤ S₀ ∧
      (∀ i w b, b ∈ Icc 0 H → ∀ s ∈ Icc 0 S, 2/5 ≤ Smooth.Q N u v x i w b s) ∧
      (∀ s ∈ Icc 0 S, ∀ b ∈ Icc 0 H, ∀ w, l ≤ Smooth.a p N u v x Finset.univ w b s ∧
        Smooth.Q N u v x Finset.univ w b s ≤ 2/3) := by
  obtain ⟨S,c,hS,hc,h⟩ := spectral_window N hN u v x hx hid
  let F : Finset (Fin m) := Finset.univ
  let D := (2 * Real.pi) ^ Module.finrank ℝ (Vec n)
  have hD : 0 < D := by unfold D; positivity
  have hw : 0 < weight p F := mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)
  have ht (s : ℝ) (hs : s ∈ Icc 0 (min S S₀)) : s ∈ Icc 0 S :=
    ⟨hs.1, (le_min_iff.mp hs.2).1⟩
  refine ⟨min S S₀, Real.log (weight p F * (1 / Real.sqrt (D * 2))),
    lt_min hS hS₀, min_le_right _ _, ?_, ?_⟩
  · intro i w b hb s hs
    have hq := (h s (ht s hs) b hb).2
    have hw' : ‖w.val‖ = 1 := by simp [Smooth.U]
    have hmin := precision_lower hc (fun z => ((hq z).1 i).1)
      (fun z => ((hq z).1 i).2) (covariance_symm N hsy _ i) w.val
    rw [hw'] at hmin
    unfold Smooth.Q
    linarith
  · intro s hs b hb w
    obtain ⟨hd,hq⟩ := h s (ht s hs) b hb
    constructor
    · apply Real.log_le_log (by positivity)
      exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (Real.sqrt_pos_of_pos (mul_pos hD hd.1))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd.2 hD.le))) hw.le
    · have hw' : ‖w.val‖ = 1 := by simp [Smooth.U]
      have hmax := precision_upper (fun z => (hq z).2) w.val
      rw [hw'] at hmax
      unfold Smooth.Q
      linarith

end Calibration.Window
