import Calibration.Cancellation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Section 5.1. Simultaneous real root branches obtained by locally inverting
the negative monic polynomial at each of its simple roots. -/
noncomputable section
open Polynomial Finset Filter Topology Calibration.Cancellation
namespace Calibration.Roots
variable {m : ℕ}

theorem at_root (h : Fin m → ℝ) (i : Fin m) : (rootPoly h).eval (h i) = 0 := by
  rw [rootPoly, eval_prod]
  exact Finset.prod_eq_zero (mem_univ i) (by simp)

theorem simple (h : Fin m → ℝ) (hinj : Function.Injective h) (i : Fin m) :
    (derivative (rootPoly h)).eval (h i) ≠ 0 := by
  rw [rootPoly, ← Finset.mul_prod_erase _ _ (mem_univ i), derivative_mul]
  simp only [eval_add, eval_mul, derivative_X_sub_C, eval_one, eval_sub, eval_X,
    eval_C, sub_self, zero_mul, one_mul, add_zero, eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr (hinj.ne (mem_erase.mp hj).1.symm)

theorem degree (x : Fin m → ℝ) : (rootPoly x).natDegree = m := by
  rw [rootPoly, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i))]
  simp

theorem factorization (hm : 0 < m) (h x : Fin m → ℝ) (w : ℝ)
    (hinj : Function.Injective x) (he : ∀ i, -(rootPoly h).eval (x i) = w) :
    rootPoly x = rootPoly h + C w := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
  · intro i
    rw [eval_sub, at_root, eval_add, eval_C, ← he i]
    ring
  · rw [Fintype.card_fin]
    have hle := natDegree_sub_le (rootPoly x) (rootPoly h + C w)
    rw [degree, natDegree_add_C, degree, max_self] at hle
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hz : rootPoly x - (rootPoly h + C w) ≠ 0 := fun h0 => by
      rw [h0, natDegree_zero] at heq
      exact hm.ne heq
    have hcoeff (y : Fin m → ℝ) : (rootPoly y).coeff m = 1 := by
      have e := coeff_natDegree (p := rootPoly y)
      rw [degree] at e
      rw [e]
      exact monic_prod_X_sub_C y univ
    have hne := leadingCoeff_ne_zero.mpr hz
    rw [← coeff_natDegree, heq, coeff_sub, coeff_add, hcoeff, hcoeff,
      coeff_C, if_neg hm.ne', add_zero, sub_self] at hne
    exact hne rfl

theorem branch (h : Fin m → ℝ) (hinj : Function.Injective h) (i : Fin m) :
    ∃ y : ℝ → ℝ, y 0 = h i ∧
      HasStrictDerivAt y (-(derivative (rootPoly h)).eval (h i))⁻¹ 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℝ), -(rootPoly h).eval (y w) = w := by
  let f := fun t => -(rootPoly h).eval t
  have hf : HasStrictDerivAt f (-(derivative (rootPoly h)).eval (h i)) (h i) :=
    ((rootPoly h).hasStrictDerivAt (h i)).neg
  have hn := neg_ne_zero.mpr (simple h hinj i)
  have hf' := hf.hasStrictFDerivAt_equiv hn
  have he : f (h i) = 0 := by simp [f, at_root]
  refine ⟨hf.localInverse f _ _ hn, ?_, ?_, ?_⟩
  · rw [← he]
    exact hf'.localInverse_apply_image
  · rw [← he]
    exact hf.to_localInverse hn
  · rw [← he]
    exact hf'.eventually_right_inverse

theorem branches {m : ℕ} (hm : 0 < m) (h : Fin m → ℝ) (hinj : Function.Injective h) :
    ∃ x : ℝ → Fin m → ℝ, x 0 = h ∧ (∀ i, ContinuousAt (fun w => x w i) 0) ∧
      ∀ᶠ w in 𝓝 (0 : ℝ), rootPoly (x w) = rootPoly h + Polynomial.C w ∧
        Function.Injective (x w) := by
  choose y hy hd he using branch h hinj
  let x := fun w i => y i w
  have hc (i : Fin m) : ContinuousAt (y i) 0 := (hd i).continuousAt
  have ht (i : Fin m) : Tendsto (y i) (𝓝 0) (𝓝 (h i)) := by
    simpa only [ContinuousAt, hy] using hc i
  have hsep : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ i j, i ≠ j → y i w ≠ y j w := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne => (hne hij).elim
    filter_upwards [((ht i).sub (ht j)).eventually_ne (sub_ne_zero.mpr (hinj.ne hij))]
      with w hw
    exact fun _ => sub_ne_zero.mp hw
  refine ⟨x, funext hy, hc, ?_⟩
  filter_upwards [hsep, eventually_all.mpr he] with w hsep' he'
  have inj : Function.Injective (x w) := fun i j heq => by_contra fun hne => hsep' i j hne heq
  exact ⟨factorization hm h _ w inj he', inj⟩
end Calibration.Roots
