import Calibration.Branches
import Mathlib.Tactic.FinCases

/-!
# Real-root certificates for the four fixed perturbations in Section 6

All interval endpoints and signs below are exact. Each shifted polynomial
has one root within 1/5 of each reference node. The intervals are pairwise
disjoint. These existence results are independent of numerical root finding.
-/
noncomputable section
namespace Calibration.Examples
open Cancellation Set Polynomial
variable {m : ℕ}

def grid (m : ℕ) (i : Fin m) : ℝ := -1 + 2 * (i.val : ℝ) / ((m:ℝ) - 1)

private theorem spacing (hm : 2 ≤ m) (hm' : m ≤ 5) {i j : Fin m} (h : i < j) :
    grid m i + 1/5 < grid m j - 1/5 := by
  have h₁ : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₂ : (m:ℝ) ≤ 5 := by exact_mod_cast hm'
  have h₃ : (i.val:ℝ) + 1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  have hd : 0 < (m:ℝ) - 1 := by linarith
  unfold grid
  field_simp
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  linarith

/-- Exact geometry needed by the fixed-perturbation part of Corollary 5.2. -/
def Certified (m : ℕ) (η : ℝ) : Prop :=
  η ≠ 0 ∧ StrictMono (grid m) ∧ ∃ y : Fin m → ℝ, StrictMono y ∧
    rootPoly y = rootPoly (grid m) + C η ∧
    (∀ i, y i ∈ Icc (grid m i - 1/5) (grid m i + 1/5)) ∧
    (∀ i, (derivative (rootPoly (grid m) + C η)).eval (y i) ≠ 0) ∧
    (∀ i j, y i ≠ grid m j)

private theorem certify {η : ℝ} (hm : 2 ≤ m) (hm' : m ≤ 5) (hη : η ≠ 0)
    (hb : ∀ i : Fin m,
      let f := fun t : ℝ => -(rootPoly (grid m)).eval t
      let l := grid m i - 1/5
      let r := grid m i + 1/5
      (f l ≤ η ∧ η ≤ f r) ∨ (f r ≤ η ∧ η ≤ f l)) :
    Certified m η := by
  let f := fun t : ℝ => -(rootPoly (grid m)).eval t
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    ((rootPoly (grid m)).hasStrictDerivAt t).continuousAt.neg
  have hroot (i : Fin m) :
      ∃ u ∈ Icc (grid m i - 1/5) (grid m i + 1/5), f u = η := by
    have hle : grid m i - 1/5 ≤ grid m i + 1/5 := by linarith
    rcases hb i with h | h
    · exact intermediate_value_Icc hle hc.continuousOn h
    · exact intermediate_value_Icc' hle hc.continuousOn h
  choose y hy he using hroot
  have hmono : StrictMono y := fun i j h =>
    (hy i).2.trans_lt ((spacing hm hm' h).trans_le (hy j).1)
  have heq := Roots.factorization (by omega) (grid m) y η hmono.injective he
  refine ⟨hη,?_,y,hmono,heq,hy,?_,Branches.disjoint_roots heq hη⟩
  · intro i j hij
    linarith [spacing hm hm' hij]
  · rw [← heq]
    exact Roots.simple y hmono.injective

set_option maxHeartbeats 2000000 in
theorem two : Certified 2 0.25 := by
  refine certify (by norm_num) (by norm_num) (by norm_num) ?_
  intro i
  fin_cases i <;> norm_num [grid, rootPoly, Polynomial.eval_prod, Fin.prod_univ_succ]

set_option maxHeartbeats 2000000 in
theorem three : Certified 3 0.12 := by
  refine certify (by norm_num) (by norm_num) (by norm_num) ?_
  intro i
  fin_cases i <;> norm_num [grid, rootPoly, Polynomial.eval_prod, Fin.prod_univ_succ]

set_option maxHeartbeats 2000000 in
theorem four : Certified 4 0.06 := by
  refine certify (by norm_num) (by norm_num) (by norm_num) ?_
  intro i
  fin_cases i <;> norm_num [grid, rootPoly, Polynomial.eval_prod, Fin.prod_univ_succ]

set_option maxHeartbeats 2000000 in
theorem five : Certified 5 0.025 := by
  refine certify (by norm_num) (by norm_num) (by norm_num) ?_
  intro i
  fin_cases i <;> norm_num [grid, rootPoly, Polynomial.eval_prod, Fin.prod_univ_succ]

end Calibration.Examples
