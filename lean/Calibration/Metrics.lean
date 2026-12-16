import Calibration.Directions
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FieldSimp

/-! The four calibration losses from Section 2 and the comparisons for lifting
in Section 3. Multisets are represented by lists with permutation matching.
Ray space is embedded by dividing each unit rank-one factor by √2. -/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Calibration.Metrics
open Calibration.Directions

variable {m n : ℕ}

def signed (x y : Vec n) := min ‖x-y‖ ‖x+y‖

theorem signed_sq (x y : Vec n) :
    signed x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * |⟪x,y⟫| := by
  rcases le_total 0 ⟪x,y⟫ with hp | hn
  · have h : ‖x-y‖ ≤ ‖x+y‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [norm_sub_sq_real, norm_add_sq_real]
      linarith
    rw [signed, min_eq_left h, norm_sub_sq_real, abs_of_nonneg hp]
    ring
  · have h : ‖x+y‖ ≤ ‖x-y‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [norm_sub_sq_real, norm_add_sq_real]
      linarith
    rw [signed, min_eq_right h, norm_add_sq_real, abs_of_nonpos hn]
    ring

theorem signed_lower {x y : Vec n} {g : ℝ} (hg : 0 < g)
    (hx : g ≤ ‖x‖) (hy : g ≤ ‖y‖) :
    g * signed x y ≤ dist (factor x) (factor y) := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [mul_pow, signed_sq, factor_sq, ← sq_abs ⟪x,y⟫]
  have h1 := pow_le_pow_left₀ hg.le (hx.trans (le_add_of_nonneg_right (norm_nonneg y))) 2
  have h2 : g^2 ≤ ‖x‖ * ‖y‖ + |⟪x,y⟫| := by
    rw [sq]
    exact (mul_le_mul hx hy hg.le (norm_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (‖x‖ - ‖y‖))
  have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr (abs_real_inner_le_norm x y))
  linarith only [h3, h4]

theorem signed_upper {x y : Vec n} {G : ℝ} (hx : ‖x‖ ≤ G) (hy : ‖y‖ ≤ G) :
    dist (factor x) (factor y) ≤ 2 * G * signed x y := by
  apply le_trans (factor_le x y)
  unfold signed
  rcases le_total ‖x-y‖ ‖x+y‖ with h | h
  · rw [min_eq_left h, mul_comm ‖x-y‖]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_add_le x y]) (norm_nonneg _)
  · rw [min_eq_right h]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_le x y]) (norm_nonneg _)

def unitFactor (x : Vec n) := (‖x‖^2)⁻¹ • factor x
def ray (x : Vec n) := (Real.sqrt 2)⁻¹ • unitFactor x

theorem unit_scaled {x : Vec n} (hx : 0 < ‖x‖) :
    ‖x‖^2 • unitFactor x = factor x := by
  rw [unitFactor, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem unit_norm {x : Vec n} (hx : 0 < ‖x‖) : ‖unitFactor x‖ = 1 := by
  rw [unitFactor, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    factor_norm, inv_mul_cancel₀ (by positivity)]

/-- This dimension-free comparison uses the equality between Frobenius norm
and trace on rank-one factors. It implies the bound in eq:norm for n ≥ 1. -/
theorem normalized_le {x y : Vec n} {g : ℝ} (hg : 0 < g)
    (hx : g ≤ ‖x‖) (hy : g ≤ ‖y‖) :
    dist (unitFactor x) (unitFactor y) ≤ (2/g^2) * dist (factor x) (factor y) := by
  have px := hg.trans_le hx
  have py := hg.trans_le hy
  have h : dist (factor y) (‖x‖ ^ 2 • unitFactor y) ≤ dist (factor x) (factor y) := by
    conv_lhs => lhs; rw [← unit_scaled py]
    rw [dist_eq_norm, ← sub_smul, norm_smul, unit_norm py, mul_one,
      Real.norm_eq_abs, ← factor_norm, ← factor_norm, abs_sub_comm, dist_eq_norm]
    exact abs_norm_sub_norm_le _ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ ‖x‖^2 * dist (unitFactor x) (unitFactor y) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le hx _) dist_nonneg
    _ = dist (factor x) (‖x‖^2 • unitFactor y) := by
      rw [← unit_scaled px, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    _ ≤ _ := by linarith [dist_triangle (factor x) (factor y) (‖x‖^2 • unitFactor y)]

theorem ray_dist (x y : Vec n) :
    dist (ray x) (ray y) = (Real.sqrt 2)⁻¹ * dist (unitFactor x) (unitFactor y) := by
  rw [ray, ray, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem ray_unit {x y : Vec n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist (ray x) (ray y) ^ 2 = 1 - ⟪x,y⟫ ^ 2 := by
  rw [ray_dist, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  simp only [unitFactor, hx, hy, one_pow, inv_one, one_smul]
  rw [factor_sq, hx, hy]
  ring

theorem ray_le {x y : Vec n} {g : ℝ} (hg : 0 < g)
    (hx : g ≤ ‖x‖) (hy : g ≤ ‖y‖) :
    dist (ray x) (ray y) ≤ ((Real.sqrt 2)⁻¹ * (2/g^2)) * dist (factor x) (factor y) := by
  rw [ray_dist, mul_assoc]
  exact mul_le_mul_of_nonneg_left (normalized_le hg hx hy) (by positivity)

section Bottleneck
variable [NeZero m]

/-- Minimize the largest pairing cost over every permutation. -/
def bottleneck (d : Fin m → Fin m → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun π : Equiv.Perm (Fin m) =>
    univ.sup' univ_nonempty (fun i => d i (π i)))

theorem optimal (d : Fin m → Fin m → ℝ) :
    ∃ π : Equiv.Perm (Fin m), ∀ i, d i (π i) ≤ bottleneck d := by
  obtain ⟨π, _, hπ⟩ := exists_mem_eq_inf' univ_nonempty
    (fun π : Equiv.Perm (Fin m) => univ.sup' univ_nonempty (fun i => d i (π i)))
  exact ⟨π, fun i => (le_sup' (fun i => d i (π i)) (mem_univ i)).trans_eq hπ.symm⟩

theorem match_le {d : Fin m → Fin m → ℝ} (π : Equiv.Perm (Fin m)) {r : ℝ}
    (h : ∀ i, d i (π i) ≤ r) : bottleneck d ≤ r :=
  (inf'_le_iff _).mpr ⟨π, mem_univ _, (sup'_le_iff _ _).mpr fun i _ => h i⟩

theorem compare_cost {d e : Fin m → Fin m → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, d i j ≤ c * e i j) : bottleneck d ≤ c * bottleneck e := by
  obtain ⟨π,hπ⟩ := optimal e
  exact match_le π fun i => (h i _).trans (mul_le_mul_of_nonneg_left (hπ i) hc)

variable {E : Type*} [PseudoMetricSpace E]

def multisetLoss (A B : Fin m → E) := bottleneck fun i j => dist (A i) (B j)
def setLoss (A B : Fin m → E) := Metric.hausdorffDist (Set.range A) (Set.range B)

theorem set_le (A B : Fin m → E) : setLoss A B ≤ multisetLoss A B := by
  obtain ⟨π,hπ⟩ := optimal (fun i j => dist (A i) (B j))
  obtain ⟨i⟩ := inferInstanceAs (Nonempty (Fin m))
  refine Metric.hausdorffDist_le_of_mem_dist (dist_nonneg.trans (hπ i)) ?_ ?_
  · rintro _ ⟨j, rfl⟩
    exact ⟨B (π j),Set.mem_range_self _,hπ j⟩
  · rintro _ ⟨j, rfl⟩
    refine ⟨A (π.symm j),Set.mem_range_self _,?_⟩
    simpa [dist_comm] using hπ (π.symm j)

theorem set_lower {A B : Fin m → E} {r : ℝ} (i : Fin m) (h : ∀ j, r ≤ dist (A i) (B j)) :
    r ≤ setLoss A B := by
  apply le_trans _ (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_range_self i)
    (Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded (Set.range_nonempty A) (Set.range_nonempty B)
      (Set.finite_range A).isBounded (Set.finite_range B).isBounded))
  apply (Metric.le_infDist (Set.range_nonempty B)).mpr
  rintro _ ⟨j,rfl⟩
  exact h j

/-- Both sides of Equation eq:dictmetric_equiv with the paper's constants. -/
theorem dictionary_equivalence {D D' : Fin m → Vec n} {g G : ℝ} (hg : 0 < g)
    (hD : ∀ i, ‖D i‖ ∈ Set.Icc g G) (hD' : ∀ i, ‖D' i‖ ∈ Set.Icc g G) :
    let d := bottleneck fun i j => signed (D i) (D' j)
    let r := multisetLoss (factor ∘ D) (factor ∘ D')
    g*d ≤ r ∧ r ≤ 2*G*d := by
  obtain ⟨i⟩ := inferInstanceAs (Nonempty (Fin m))
  have hG := hg.trans_le ((hD i).1.trans (hD i).2)
  constructor
  · obtain ⟨π,hπ⟩ := optimal (fun i j => dist (factor (D i)) (factor (D' j)))
    rw [mul_comm, ← le_div_iff₀ hg]
    exact match_le π fun j => (le_div_iff₀ hg).mpr (by
      rw [mul_comm]
      exact (signed_lower hg (hD j).1 (hD' (π j)).1).trans (hπ j))
  · exact compare_cost (by positivity) fun j k => signed_upper (hD j).2 (hD' k).2

theorem ray_bottleneck {D D' : Fin m → Vec n} {g : ℝ} (hg : 0 < g)
    (hD : ∀ i, g ≤ ‖D i‖) (hD' : ∀ i, g ≤ ‖D' i‖) :
    multisetLoss (ray ∘ D) (ray ∘ D') ≤
      ((Real.sqrt 2)⁻¹ * (2/g^2)) * multisetLoss (factor ∘ D) (factor ∘ D') :=
  compare_cost (by positivity) fun i j => ray_le hg (hD i) (hD' j)

end Bottleneck

end Calibration.Metrics
