import Calibration.Spectral
import Calibration.Factor

/-!
# Whitening at the collapsed dictionary

The noise plus the all-active signal covariance at zero angular scale
determines a single change of coordinates. It applies to every activation
subset, scale and perturbation of the dictionary.
-/

noncomputable section
namespace Calibration.Whitening
open Directions Spectral
open scoped RealInnerProductSpace

variable {n m : ℕ}

/-- The mixed bilinear form of a subset covariance. -/
theorem bilinear (S : Vec n →L[ℝ] Vec n) (D : Fin m → Vec n)
    (A : Finset (Fin m)) (x y : Vec n) :
    ⟪x,covariance S D A y⟫ = ⟪x,S y⟫ + ∑ i ∈ A, ⟪x,D i⟫ * ⟪y,D i⟫ := by
  rw [covariance, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    inner_add_right, inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply, real_inner_smul_right,
    real_inner_comm y (D i), mul_comm]

/-- Every subset inherits symmetry of the noise covariance. -/
theorem symmetric (S : Vec n →L[ℝ] Vec n) (hs : ∀ x y, ⟪x,S y⟫ = ⟪y,S x⟫)
    (D : Fin m → Vec n) (A : Finset (Fin m)) (x y : Vec n) :
    ⟪x,covariance S D A y⟫ = ⟪y,covariance S D A x⟫ := by
  rw [bilinear, bilinear, hs x y]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- Every subset inherits strict positivity of the noise covariance. -/
theorem positive (S : Vec n →L[ℝ] Vec n) (hp : ∀ x, x ≠ 0 → 0 < ⟪x,S x⟫)
    (D : Fin m → Vec n) (A : Finset (Fin m)) (x : Vec n) (hx : x ≠ 0) :
    0 < ⟪x,covariance S D A x⟫ := by
  rw [covariance_form]
  exact add_pos_of_pos_of_nonneg (hp x hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A change of coordinates and its adjoint transport the full quadratic
form, including the signal contribution from an arbitrary activation set. -/
theorem transport (S : Vec n →L[ℝ] Vec n) (e : Vec n ≃L[ℝ] Vec n)
    (L N : Vec n →L[ℝ] Vec n)
    (hL : ∀ t y, ⟪L t,y⟫ = ⟪e y,t⟫)
    (hN : ∀ t, ⟪t,N t⟫ = ⟪L t,S (L t)⟫)
    (D : Fin m → Vec n) (A : Finset (Fin m)) (t : Vec n) :
    ⟪t,covariance N (fun i => e (D i)) A t⟫ = ⟪L t,covariance S D A (L t)⟫ := by
  rw [covariance_form, covariance_form, hN]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hL, real_inner_comm t (e (D i))]

/-- Construct the common whitening map, the frequency transformation and
the new noise covariance from the original positive definite noise and
collapsed atom. The result also holds for zero or one source. -/
theorem exists_map (S : Vec n →L[ℝ] Vec n) (hs : ∀ x y, ⟪x,S y⟫ = ⟪y,S x⟫)
    (hp : ∀ x, x ≠ 0 → 0 < ⟪x,S x⟫) (d : Vec n) :
    ∃ (e : Vec n ≃L[ℝ] Vec n) (L N : Vec n →L[ℝ] Vec n),
      (∀ t y, ⟪L t,y⟫ = ⟪e y,t⟫) ∧
      (∀ x y, ⟪x,N y⟫ = ⟪y,N x⟫) ∧
      (∀ x, x ≠ 0 → 0 < ⟪x,N x⟫) ∧
      (∀ t, ⟪t,N t⟫ = ⟪L t,S (L t)⟫) ∧
      covariance N (fun _ : Fin m => e d) Finset.univ = ContinuousLinearMap.id ℝ (Vec n) := by
  let D := fun _ : Fin m => d
  obtain ⟨T,hT,_,_,hTs⟩ := Factor.square (covariance S D Finset.univ)
    (symmetric S hs D _) (positive S hp D _)
  let e := T.symm
  let L := e.toContinuousLinearMap
  let N := L.comp (S.comp L)
  have he (x y : Vec n) : ⟪e x,y⟫ = ⟪x,e y⟫ := by
    have h := hTs (T.symm x) (T.symm y)
    rw [T.apply_symm_apply, T.apply_symm_apply] at h
    exact h.symm
  have hN (x y : Vec n) : ⟪x,N y⟫ = ⟪e x,S (e y)⟫ := (he x (S (e y))).symm
  refine ⟨e,L,N,fun t y => (he t y).trans (real_inner_comm _ _), ?_, ?_,
    fun t => hN t t, ?_⟩
  · intro x y
    rw [hN, hN, hs]
  · intro x hx
    rw [hN]
    exact hp (e x) (fun h => hx (e.injective (h.trans (map_zero e).symm)))
  · apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℝ
    intro x
    have h := hT (e x) (e y)
    rw [bilinear, show T (e x) = x from T.apply_symm_apply x,
      show T (e y) = y from T.apply_symm_apply y] at h
    rw [ContinuousLinearMap.id_apply, bilinear, hN, ← he x d, ← he y d]
    exact h

end Calibration.Whitening
