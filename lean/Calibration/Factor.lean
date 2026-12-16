import Calibration.Spectral
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# A common symmetric whitening factor

In the finite-dimensional real model we take the positive square root in
an orthonormal eigenbasis. The same continuous linear equivalence yields
both quadratic forms and the determinant in the Gaussian transformation.
-/

noncomputable section
namespace Calibration.Factor
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem root (A : E →L[ℝ] E) (hs : ∀ x y, ⟪x,A y⟫ = ⟪y,A x⟫)
    (hp : ∀ x, x ≠ 0 → 0 < ⟪x,A x⟫) :
    ∃ R : E →ₗ[ℝ] E, (∀ x, R (R x) = A x) ∧ (∀ x y, ⟪R x,y⟫ = ⟪x,R y⟫) := by
  have h : A.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪A x,y⟫ = ⟪x,A y⟫
    rw [real_inner_comm y (A x), hs]
  let n := Module.finrank ℝ E
  let U := (h.eigenvectorBasis (n := n) rfl).repr
  let a := h.eigenvalues (n := n) rfl
  have ha (i : Fin n) : 0 ≤ a i := by
    apply eigenvalue_nonneg_of_nonneg (h.hasEigenvalue_eigenvalues rfl i)
    intro x
    rw [RCLike.re_to_real]
    by_cases hx : x = 0
    · simp [hx]
    · exact (hp x hx).le
  let v (x : E) : EuclideanSpace ℝ (Fin n) :=
    (WithLp.equiv 2 _).symm (fun i => Real.sqrt (a i) * U x i)
  let R : E →ₗ[ℝ] E :=
    { toFun := fun x => U.symm (v x)
      map_add' := by
        intro x y
        rw [← map_add]
        apply congrArg U.symm
        apply PiLp.ext
        intro i
        change Real.sqrt (a i) * U (x+y) i =
          Real.sqrt (a i) * U x i + Real.sqrt (a i) * U y i
        rw [map_add, PiLp.add_apply, mul_add]
      map_smul' := by
        intro c x
        rw [RingHom.id_apply, ← map_smul]
        apply congrArg U.symm
        apply PiLp.ext
        intro i
        change Real.sqrt (a i) * U (c • x) i = c * (Real.sqrt (a i) * U x i)
        rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_left_comm] }
  have coord (x : E) (i : Fin n) : U (R x) i = Real.sqrt (a i) * U x i := by
    change U (U.symm (v x)) i = _
    rw [U.apply_symm_apply]
    rfl
  refine ⟨R, ?_, ?_⟩
  · intro x
    apply U.injective
    apply PiLp.ext
    intro i
    rw [coord, coord, ← mul_assoc, ← sq, Real.sq_sqrt (ha i)]
    exact (h.eigenvectorBasis_apply_self_apply rfl x i).symm
  · intro x y
    rw [← U.inner_map_map, ← U.inner_map_map x (R y),
      Directions.inner_eq_sum, Directions.inner_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coord, coord]
    ring

/-- The covariance, inverse covariance and volume factor are all realized
by one self-adjoint continuous linear equivalence. -/
theorem square (A : E →L[ℝ] E) (hs : ∀ x y, ⟪x,A y⟫ = ⟪y,A x⟫)
    (hp : ∀ x, x ≠ 0 → 0 < ⟪x,A x⟫) :
    ∃ T : E ≃L[ℝ] E, (∀ x y, ⟪x,A y⟫ = ⟪T x,T y⟫) ∧
      (∀ x y, ⟪x,A.inverse y⟫ = ⟪T.symm x,T.symm y⟫) ∧
      A.det = T.toContinuousLinearMap.det ^ 2 ∧ (∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫) := by
  obtain ⟨R,hR,hsym⟩ := root A hs hp
  have hi : Function.Injective R := by
    apply (injective_iff_map_eq_zero R).mpr
    intro x hx
    by_contra hne
    have hpos := hp x hne
    rw [← hR, hx, map_zero, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  let T := (LinearEquiv.ofBijective R
    ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  have hsq (x : E) : T (T x) = A x := hR x
  have ht (x y : E) : ⟪T x,y⟫ = ⟪x,T y⟫ := hsym x y
  have heq : A = (T.trans T).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x => (hsq x).symm
  refine ⟨T, ?_, ?_, ?_, ht⟩
  · intro x y
    rw [ht, hsq]
  · intro x y
    rw [heq, ContinuousLinearMap.inverse_equiv]
    change ⟪x,T.symm (T.symm y)⟫ = ⟪T.symm x,T.symm y⟫
    have h₁ := ht (T.symm x) (T.symm (T.symm y))
    rw [T.apply_symm_apply, T.apply_symm_apply] at h₁
    exact h₁
  · rw [heq, sq]
    exact LinearMap.det_comp T.toLinearEquiv.toLinearMap T.toLinearEquiv.toLinearMap

/-- A strictly positive symmetric covariance has positive determinant. -/
theorem det_pos (A : E →L[ℝ] E) (hs : ∀ x y, ⟪x,A y⟫ = ⟪y,A x⟫)
    (hp : ∀ x, x ≠ 0 → 0 < ⟪x,A x⟫) : 0 < A.det := by
  obtain ⟨T, _, _, hd, _⟩ := square A hs hp
  rw [hd]
  apply sq_pos_iff.mpr
  change LinearMap.det T.toLinearEquiv.toLinearMap ≠ 0
  rw [← LinearEquiv.coe_det]
  exact Units.ne_zero _

end Calibration.Factor
