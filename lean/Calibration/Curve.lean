import Calibration.Matching
import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation on the normalized moment curve in every dimension

The paper transfers powers of the conditional variance before converting
them to cumulants. Here the conversion is done first, on measured rows.
The scaled difference at order k is still polynomial after multiplication
by the row norm to power 2k. Only the Q measured nodes enter the error.
-/
noncomputable section
namespace Calibration.Curve
open Matching Directions Finset Polynomial
open scoped RealInnerProductSpace

variable {m n q : ℕ}

def lin (x : Vec n) : ℝ[X] := ∑ i : Fin n, C (x i) * X ^ i.val

def powers (D : Fin m → Vec n) (k : ℕ) : ℝ[X] := ∑ i, lin (D i) ^ (2*k)

def difference (D D' : Fin m → Vec n) (a b : ℝ) (k : ℕ) : ℝ[X] :=
  C a * powers D k - C b * powers D' k

theorem degree_powers (D : Fin m → Vec n) (k : ℕ) :
    (powers D k).natDegree ≤ 2*k*(n-1) := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_pow]
  apply Nat.mul_le_mul_left
  unfold lin
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  omega

theorem degree_difference (D D' : Fin m → Vec n) (a b : ℝ) {k : ℕ} (hk : k ≤ 2*m) :
    (difference D D' a b k).degree < ↑(univ : Finset (Fin (4*m*(n-1)+1))).card := by
  have hn : (difference D D' a b k).natDegree ≤ 2*k*(n-1) :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (degree_powers D k))
      ((natDegree_C_mul_le _ _).trans (degree_powers D' k)))
  apply lt_of_le_of_lt degree_le_natDegree
  rw [card_univ, Fintype.card_fin]
  have h : (difference D D' a b k).natDegree < 4*m*(n-1)+1 :=
    Nat.lt_succ_of_le (hn.trans (Nat.mul_le_mul_right _ (by omega : 2*k ≤ 4*m)))
  exact_mod_cast h

theorem row_lower (hn : 0 < n) (z : ℝ) : 1 ≤ ‖row n z‖ := by
  have h := PiLp.norm_apply_le (row n z) (⟨0,hn⟩ : Fin n)
  change ‖z ^ (0:ℕ)‖ ≤ ‖row n z‖ at h
  simpa using h

theorem lin_eval (hn : 0 < n) (x : Vec n) (z : ℝ) :
    (lin x).eval z = ‖row n z‖ * ⟪unitRow n z, x⟫ := by
  have hz := norm_ne_zero_iff.mpr (row_ne hn z)
  rw [unitRow, real_inner_smul_left, mul_inv_cancel_left₀ hz,
    inner_eq_sum, lin, eval_finset_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, eval_pow, eval_X]
  exact mul_comm _ _

theorem powers_eval (hn : 0 < n) (D : Fin m → Vec n) (k : ℕ) (z : ℝ) :
    (powers D k).eval z = ‖row n z‖^(2*k) * projectedSum (unitRow n z) D k := by
  rw [powers, eval_finset_sum, projectedSum, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_pow, lin_eval hn, mul_pow, ← pow_mul]

theorem difference_eval (hn : 0 < n) (D D' : Fin m → Vec n) (a b : ℝ) (k : ℕ) (z : ℝ) :
    |(difference D D' a b k).eval z| = ‖row n z‖^(2*k) *
      |a * projectedSum (unitRow n z) D k - b * projectedSum (unitRow n z) D' k| := by
  rw [difference,eval_sub,eval_mul,eval_mul,eval_C,eval_C,powers_eval hn,powers_eval hn,
      mul_left_comm a,mul_left_comm b,← mul_sub,abs_mul,abs_of_nonneg (by positivity)]

/-- A usable uniform constant for interpolation at one fixed scalar.
Its dependence on the row geometry is explicit. -/
def rowCost (t : Fin (4*m*(n-1)+1) → ℝ) (z : ℝ) :=
  ∑ i, ‖row n (t i)‖^(4*m) * |(Lagrange.basis univ t i).eval z|

theorem rowCost_nonneg (t : Fin (4*m*(n-1)+1) → ℝ) (z : ℝ) : 0 ≤ rowCost (m:=m) (n:=n) t z :=
  sum_nonneg fun _ _ => by positivity

theorem interpolation_bound {t : Fin (4*m*(n-1)+1) → ℝ} (ht : Function.Injective t)
    {p : ℝ[X]} (hp : p.degree < ↑(univ : Finset (Fin (4*m*(n-1)+1))).card)
    {η : ℝ} (h : ∀ i, |p.eval (t i)| ≤ ‖row n (t i)‖^(4*m) * η) (z : ℝ) :
    |p.eval z| ≤ rowCost (m:=m) (n:=n) t z * η := by
  rw [Lagrange.eq_interpolate ht.injOn hp, Lagrange.interpolate_apply, eval_finset_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [rowCost, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [eval_mul, eval_C, abs_mul]
  exact (mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)).trans_eq (by ring)

/-- Transfer of both the cumulant comparison and ordinary power sum discrepancy. -/
theorem transfer (hn : 0 < n) {t : Fin (4*m*(n-1)+1) → ℝ} (ht : Function.Injective t) (u : Fin q → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D D' : Fin m → Vec n) (a b : ℝ) (k : ℕ), k ≤ 2*m →
      ∀ η : ℝ, 0 ≤ η →
      (∀ i, |a * projectedSum (unitRow n (t i)) D k -
        b * projectedSum (unitRow n (t i)) D' k| ≤ η) →
      ∀ j, |a * projectedSum (unitRow n (u j)) D k -
        b * projectedSum (unitRow n (u j)) D' k| ≤ C * η := by
  refine ⟨∑ j, rowCost (m:=m) (n:=n) t (u j), sum_nonneg fun _ _ => rowCost_nonneg (m:=m) (n:=n) _ _, ?_⟩
  intro D D' a b k hk η hη h j
  have hnode (i : Fin (4*m*(n-1)+1)) :
      |(difference D D' a b k).eval (t i)| ≤ ‖row n (t i)‖^(4*m) * η := by
    rw [difference_eval hn]
    exact mul_le_mul (pow_le_pow_right₀ (row_lower hn _) (by omega)) (h i)
      (abs_nonneg _) (by positivity)
  have hi := interpolation_bound (m:=m) (n:=n) ht (degree_difference D D' a b hk) hnode (u j)
  rw [difference_eval hn] at hi
  have hc : rowCost (m:=m) (n:=n) t (u j) ≤ ∑ r, rowCost (m:=m) (n:=n) t (u r) :=
    single_le_sum (f := fun r => rowCost (m:=m) (n:=n) t (u r))
      (fun _ _ => rowCost_nonneg (m:=m) (n:=n) _ _) (mem_univ j)
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (row_lower hn (u j)))).trans
    (hi.trans (mul_le_mul_of_nonneg_right hc hη))

end Calibration.Curve
