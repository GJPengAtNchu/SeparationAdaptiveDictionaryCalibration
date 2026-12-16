import Calibration.Metrics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Geometry of the angular dictionaries in Section 5. The data for the two
root lists consist of a uniform bound, a minimum reference gap and two-sided
branch displacement bounds. All four target distances are controlled. -/

open scoped RealInnerProductSpace
open Real Calibration.Metrics Calibration.Directions
noncomputable section
namespace Calibration.Angles
variable {m n : ℕ}

def direction (h : 2 ≤ n) (a : ℝ) : Vec n :=
  cos a • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) +
  sin a • EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ)

theorem direction_inner (h : 2 ≤ n) (a b : ℝ) :
    ⟪direction h a, direction h b⟫ = cos (a-b) := by
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  simp [direction, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply,
    hne, Ne.symm hne, cos_sub]
  ring

theorem direction_norm (h : 2 ≤ n) (a : ℝ) : ‖direction h a‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [← real_inner_self_eq_norm_sq, direction_inner, sub_self, cos_zero, one_pow]

theorem factor_smul (g : ℝ) (x : Vec n) : factor (g • x) = g^2 • factor x := by
  apply PiLp.ext
  intro ij
  change (g * x ij.1) * (g * x ij.2) = g^2 * (x ij.1 * x ij.2)
  ring

theorem unitFactor_smul {g : ℝ} (hg : 0 < g) (x : Vec n) :
    unitFactor (g • x) = unitFactor x := by
  rw [unitFactor, factor_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hg, smul_smul, mul_pow,
    mul_inv, mul_comm (g^2)⁻¹, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, unitFactor]

theorem ray_angle (h : 2 ≤ n) {g : ℝ} (hg : 0 < g) (a b : ℝ) :
    dist (ray (g • direction h a)) (ray (g • direction h b)) =
      1 * |sin (a-b)| := by
  rw [ray,ray,unitFactor_smul hg,unitFactor_smul hg,one_mul]
  change dist (ray (direction h a)) (ray (direction h b)) = _
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [ray_unit (direction_norm h a) (direction_norm h b), direction_inner, sq_abs]
  linarith [sin_sq_add_cos_sq (a-b)]

theorem factor_angle (h : 2 ≤ n) (g a b : ℝ) :
    dist (factor (g • direction h a)) (factor (g • direction h b)) =
      (√2 * g^2) * |sin (a-b)| := by
  rw [factor_smul, factor_smul, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, factor_sq, direction_norm, direction_norm, direction_inner,
    mul_pow (√2*g^2), mul_pow, sq_sqrt (by norm_num), sq_abs]
  linear_combination -2 * (g^2)^2 * sin_sq_add_cos_sq (a-b)

def path (h : 2 ≤ n) (g s : ℝ) (x : Fin m → ℝ) (i : Fin m) : Vec n :=
  g • direction h (s * x i)

theorem path_gain (h : 2 ≤ n) {g : ℝ} (hg : 0 < g) (s : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    ‖path h g s x i‖ = g := by
  rw [path,norm_smul,direction_norm,mul_one,Real.norm_eq_abs,abs_of_pos hg]

/-- Here l and L bound the displacement per unit perturbation. A sufficiently
small perturbation is expressed by the last inequality. -/
structure Branches (x y : Fin m → ℝ) (H δ l L η : ℝ) : Prop where
  x_bound : ∀ i, |x i| ≤ H
  y_bound : ∀ i, |y i| ≤ H
  separated : ∀ i j, i ≠ j → δ ≤ |x i - x j|
  lower : ∀ i, l * |η| ≤ |x i - y i|
  upper : ∀ i, |x i - y i| ≤ L * |η|
  small : L * |η| ≤ δ / 4

variable {x y : Fin m → ℝ} {H δ l L η s g : ℝ}

theorem Branches.cross (hb : Branches x y H δ l L η) (i j : Fin m) :
    l * |η| ≤ |x i - y j| := by
  by_cases h : i = j
  · rw [h]; exact hb.lower _
  · linarith [hb.lower j, hb.upper j, hb.small, hb.separated i j h, abs_sub_comm (x j) (y j),
      abs_sub_le (x i) (y j) (x j), abs_nonneg (x j - y j)]

theorem Branches.gaps (hb : Branches x y H δ l L η) (i j : Fin m) (hij : i ≠ j) :
    δ/2 ≤ |x i - x j| ∧ δ/2 ≤ |y i - y j| := by
  constructor
  · linarith [hb.separated i j hij, abs_nonneg (x i - x j)]
  · linarith [hb.separated i j hij, hb.upper i, hb.upper j, hb.small,
      abs_sub_comm (x j) (y j), abs_sub_le (x i) (y i) (x j), abs_sub_le (y i) (y j) (x j)]

private theorem sin_lower (hs : 0 < s) (hsH : s * (2*H) ≤ π/2)
    {a b r : ℝ} (ha : |a| ≤ H) (hb : |b| ≤ H) (hr : r ≤ |a-b|) :
    2/π * (s*r) ≤ |sin (s*a - s*b)| := by
  have h : |s*a-s*b| = s * |a-b| := by rw [← mul_sub, abs_mul, abs_of_pos hs]
  have hu : |s*a-s*b| ≤ π/2 := by
    rw [h]
    exact (mul_le_mul_of_nonneg_left (by linarith [abs_sub a b]) hs.le).trans hsH
  apply le_trans _ (mul_abs_le_abs_sin hu)
  rw [h]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hs.le) (by positivity)

/-- Lower bound on the internal gap of both dictionaries, and a uniform
upper bound on each pairwise distance. -/
theorem internal (h : 2 ≤ n) (hs : 0 < s) (hsH : s * (2*H) ≤ π/2)
    (hb : Branches x y H δ l L η) (g : ℝ) (i j : Fin m) (hij : i ≠ j) :
    let lower := (√2 * g^2 * (δ / π)) * s
    let upper := (√2 * g^2 * (2 * H)) * s
    dist (factor (path h g s x i)) (factor (path h g s x j)) ∈ Set.Icc lower upper ∧
    dist (factor (path h g s y i)) (factor (path h g s y j)) ∈ Set.Icc lower upper := by
  have aux (z : Fin m → ℝ) (hz : ∀ k, |z k| ≤ H) (hd : δ/2 ≤ |z i - z j|) :
      dist (factor (path h g s z i)) (factor (path h g s z j)) ∈
        Set.Icc ((√2 * g^2 * (δ / π)) * s) ((√2 * g^2 * (2 * H)) * s) := by
    rw [path, path, factor_angle]
    constructor
    · convert mul_le_mul_of_nonneg_left (sin_lower hs hsH (hz i) (hz j) hd)
        (show 0 ≤ √2 * g^2 by positivity) using 1
      ring
    · have hu : |sin (s*z i - s*z j)| ≤ s*(2*H) := by
        apply abs_sin_le_abs.trans
        rw [← mul_sub, abs_mul, abs_of_pos hs]
        exact mul_le_mul_of_nonneg_left (by linarith [abs_sub (z i) (z j),hz i,hz j]) hs.le
      exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)
  exact ⟨aux x hb.x_bound (hb.gaps i j hij).1, aux y hb.y_bound (hb.gaps i j hij).2⟩

/-- Both multiset and support set losses fall in the same interval.
The upper bound uses the identity permutation and the lower bound uses
all cross distances, so ties between different matchings cause no problem. -/
def Resolution [NeZero m] (A B : Fin m → Factors n) (K l L s η : ℝ) : Prop :=
  (K * (2/π) * l) * s * |η| ≤ setLoss A B ∧
    setLoss A B ≤ multisetLoss A B ∧ multisetLoss A B ≤ (K * L) * s * |η|

private theorem resolution [NeZero m] (hs : 0 < s) (hsH : s * (2*H) ≤ π/2)
    (hb : Branches x y H δ l L η) {A B : Fin m → Factors n} {K : ℝ}
    (hk : 0 ≤ K) (hd : ∀ i j, dist (A i) (B j) = K * |sin (s*x i - s*y j)|) :
    Resolution A B K l L s η := by
  obtain ⟨i⟩ := inferInstanceAs (Nonempty (Fin m))
  refine ⟨set_lower i ?_, set_le _ _, match_le (Equiv.refl _) ?_⟩
  · intro j
    rw [hd]
    convert mul_le_mul_of_nonneg_left (sin_lower hs hsH (hb.x_bound i) (hb.y_bound j)
      (hb.cross i j)) hk using 1
    ring
  · intro j
    rw [Equiv.refl_apply, hd]
    have hu : |sin (s*x j - s*y j)| ≤ s*(L*|η|) := by
      apply abs_sin_le_abs.trans
      rw [← mul_sub, abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left (hb.upper j) hs.le
    exact (mul_le_mul_of_nonneg_left hu hk).trans_eq (by ring)

/-- Equation eq:lowersep for the four metrics. -/
theorem four_targets [NeZero m] (h : 2 ≤ n) (hg : 0 < g)
    (hs : 0 < s) (hsH : s * (2*H) ≤ π/2) (hb : Branches x y H δ l L η) :
    let D := path h g s x
    let D' := path h g s y
    Resolution (factor ∘ D) (factor ∘ D') (√2 * g^2) l L s η ∧
      Resolution (ray ∘ D) (ray ∘ D') 1 l L s η :=
  ⟨resolution hs hsH hb (by positivity) (fun i j => factor_angle h _ _ _),
   resolution hs hsH hb zero_le_one (fun i j => ray_angle h hg _ _)⟩

end Calibration.Angles
