import Calibration.Matching
import Mathlib.LinearAlgebra.Lagrange

/-!
# Supplementary planar interpolation for the tensor construction

For n = 2 the tensor bank uses 4m+3 rows. After undoing row normalization, a
scaled difference of order-k projected sums is a univariate polynomial of
degree at most 2k. Interpolation transfers this discrepancy to every row of
a fixed auxiliary bank, uniformly over all k ≤ 2m+1. The two coefficients
may differ, which allows the two models to have different activation rates.
-/
noncomputable section
namespace Calibration.Plane
open Matching Directions Finset Polynomial
open scoped RealInnerProductSpace

variable {m q : ℕ}

def lin (x : Vec 2) : ℝ[X] := C (x 0) + C (x 1) * X

def powers (D : Fin m → Vec 2) (k : ℕ) : ℝ[X] := ∑ i, lin (D i) ^ (2*k)

def difference (D D' : Fin m → Vec 2) (a b : ℝ) (k : ℕ) : ℝ[X] :=
  C a * powers D k - C b * powers D' k

theorem degree_powers (D : Fin m → Vec 2) (k : ℕ) :
    (powers D k).natDegree ≤ 2*k := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_pow]
  apply mul_le_of_le_one_right (Nat.zero_le _)
  apply (natDegree_add_le _ _).trans
  exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))

theorem degree_difference (D D' : Fin m → Vec 2) (a b : ℝ) {k : ℕ} (hk : k ≤ 2*m+1) :
    (difference D D' a b k).degree < ↑(univ : Finset (Fin (4*m+3))).card := by
  have hn : (difference D D' a b k).natDegree ≤ 2*k :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (degree_powers D k))
      ((natDegree_C_mul_le _ _).trans (degree_powers D' k)))
  apply lt_of_le_of_lt degree_le_natDegree
  rw [card_univ, Fintype.card_fin]
  have h : (difference D D' a b k).natDegree < 4*m+3 := by omega
  exact_mod_cast h

theorem row_lower (z : ℝ) : 1 ≤ ‖row 2 z‖ := by
  have h := PiLp.norm_apply_le (row 2 z) (0 : Fin 2)
  change ‖z ^ (0:ℕ)‖ ≤ ‖row 2 z‖ at h
  simpa using h

theorem lin_eval (x : Vec 2) (z : ℝ) :
    (lin x).eval z = ‖row 2 z‖ * ⟪unitRow 2 z, x⟫ := by
  have hn := norm_ne_zero_iff.mpr (row_ne (by decide : 0 < 2) z)
  rw [unitRow, real_inner_smul_left, mul_inv_cancel_left₀ hn,
    inner_eq_sum, Fin.sum_univ_two, lin, eval_add, eval_mul, eval_C, eval_C, eval_X]
  change x 0 + x 1 * z = z^(0:ℕ) * x 0 + z^(1:ℕ) * x 1
  ring

theorem powers_eval (D : Fin m → Vec 2) (k : ℕ) (z : ℝ) :
    (powers D k).eval z = ‖row 2 z‖^(2*k) * projectedSum (unitRow 2 z) D k := by
  rw [powers, eval_finset_sum, projectedSum, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_pow, lin_eval, mul_pow, ← pow_mul]

theorem difference_eval (D D' : Fin m → Vec 2) (a b : ℝ) (k : ℕ) (z : ℝ) :
    |(difference D D' a b k).eval z| = ‖row 2 z‖^(2*k) *
      |a * projectedSum (unitRow 2 z) D k - b * projectedSum (unitRow 2 z) D' k| := by
  rw [difference,eval_sub,eval_mul,eval_mul,eval_C,eval_C,powers_eval,powers_eval,
      mul_left_comm a,mul_left_comm b,← mul_sub,abs_mul,abs_of_nonneg (by positivity)]

/-- A usable uniform constant for interpolation at one fixed scalar.
Its dependence on the row geometry is explicit. -/
def rowCost (t : Fin (4*m+3) → ℝ) (z : ℝ) :=
  ∑ i, ‖row 2 (t i)‖^(4*m+2) * |(Lagrange.basis univ t i).eval z|

theorem rowCost_nonneg (t : Fin (4*m+3) → ℝ) (z : ℝ) : 0 ≤ rowCost t z :=
  sum_nonneg fun _ _ => by positivity

theorem interpolation_bound {t : Fin (4*m+3) → ℝ} (ht : Function.Injective t)
    {p : ℝ[X]} (hp : p.degree < ↑(univ : Finset (Fin (4*m+3))).card)
    {η : ℝ} (h : ∀ i, |p.eval (t i)| ≤ ‖row 2 (t i)‖^(4*m+2) * η) (z : ℝ) :
    |p.eval z| ≤ rowCost t z * η := by
  rw [Lagrange.eq_interpolate ht.injOn hp, Lagrange.interpolate_apply, eval_finset_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [rowCost, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [eval_mul, eval_C, abs_mul]
  exact (mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)).trans_eq (by ring)

/-- Transfer of both the cumulant comparison and ordinary power sum discrepancy. -/
theorem transfer {t : Fin (4*m+3) → ℝ} (ht : Function.Injective t) (u : Fin q → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D D' : Fin m → Vec 2) (a b : ℝ) (k : ℕ), k ≤ 2*m+1 →
      ∀ η : ℝ, 0 ≤ η →
      (∀ i, |a * projectedSum (unitRow 2 (t i)) D k -
        b * projectedSum (unitRow 2 (t i)) D' k| ≤ η) →
      ∀ j, |a * projectedSum (unitRow 2 (u j)) D k -
        b * projectedSum (unitRow 2 (u j)) D' k| ≤ C * η := by
  refine ⟨∑ j, rowCost t (u j), sum_nonneg fun _ _ => rowCost_nonneg _ _, ?_⟩
  intro D D' a b k hk η hη h j
  have hnode (i : Fin (4*m+3)) :
      |(difference D D' a b k).eval (t i)| ≤ ‖row 2 (t i)‖^(4*m+2) * η := by
    rw [difference_eval]
    exact mul_le_mul (pow_le_pow_right₀ (row_lower _) (by omega)) (h i)
      (abs_nonneg _) (by positivity)
  have hi := interpolation_bound ht (degree_difference D D' a b hk) hnode (u j)
  rw [difference_eval] at hi
  have hc : rowCost t (u j) ≤ ∑ r, rowCost t (u r) :=
    single_le_sum (f := fun r => rowCost t (u r))
      (fun _ _ => rowCost_nonneg _ _) (mem_univ j)
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (row_lower (u j)))).trans
    (hi.trans (mul_le_mul_of_nonneg_right hc hη))

end Calibration.Plane
