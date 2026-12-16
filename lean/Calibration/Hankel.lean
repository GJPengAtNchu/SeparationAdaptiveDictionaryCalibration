import Calibration.AnyRow

/-!
# What the direct bank sees of the covariance

The anti-diagonal index turns the direct projectors into a scaled moment
curve of length 2n−1. The resulting blind directions concern the population
cosine means. No claim about the joint law of empirical means is required.
-/

noncomputable section
namespace Calibration.Hankel

open MeasureTheory Set Module Directions Independent
open scoped RealInnerProductSpace

variable {n m q : ℕ}

/-- Fill a matrix by placing one scalar on each anti-diagonal. -/
def fill (n : ℕ) : Vec (2*n-1) →ₗ[ℝ] Factors n where
  toFun x := (WithLp.equiv 2 _).symm fun ij : Fin n × Fin n =>
    x ⟨ij.1.val + ij.2.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Hankel subspace in Frobenius coordinates. -/
def space (n : ℕ) := LinearMap.range (fill n)

theorem injective (n : ℕ) : Function.Injective (fill n) := by
  intro x y h
  apply PiLp.ext
  intro p
  let i : Fin n := ⟨min p.val (n-1), by omega⟩
  let j : Fin n := ⟨p.val - i.val, by simp only [i]; omega⟩
  have e : (⟨i.val + j.val, by omega⟩ : Fin (2*n-1)) = p := by
    apply Fin.ext
    simp only [i,j]
    omega
  have hentry := congrArg (fun z : Factors n => z (i,j)) h
  change x ⟨i.val + j.val, by omega⟩ = y ⟨i.val + j.val, by omega⟩ at hentry
  rwa [e] at hentry

theorem dimension (n : ℕ) : finrank ℝ (space n) = 2*n-1 := by
  rw [space, LinearMap.finrank_range_of_inj (injective n), finrank_euclideanSpace_fin]

private def powers (n : ℕ) (t : ℝ) : Vec (2*n-1) :=
  (‖row n t‖⁻¹)^2 • row (2*n-1) t

private theorem projector (n : ℕ) (t : ℝ) :
    fill n (powers n t) = factor (unitRow n t) := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  change (‖row n t‖⁻¹)^2 * t^(i.val+j.val) =
    (‖row n t‖⁻¹ * t^i.val) * (‖row n t‖⁻¹ * t^j.val)
  rw [pow_add]
  ring

private theorem powers_span (hn : 0 < n) (hq : 2*n-1 ≤ q) {t : Fin q → ℝ}
    (ht : Function.Injective t) :
    Submodule.span ℝ (Set.range (fun r => powers n (t r))) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro x hx
  have he : Function.Injective (fun i : Fin (2*n-1) => t (Fin.castLE hq i)) :=
    ht.comp (Fin.castLE_injective hq)
  have hz : (fun i => x i) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero he
    intro i
    let r := Fin.castLE hq i
    have h := (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span (mem_range_self r))
    change ⟪powers n (t r),x⟫ = 0 at h
    rw [powers, real_inner_smul_left, mul_eq_zero] at h
    have h' := h.resolve_left (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr (row_ne hn _))))
    rw [inner_eq_sum] at h'
    exact h'
  exact PiLp.ext fun i => congrFun hz i

/-- Any sufficiently large set of moment-curve projectors spans the
Hankel space, including the measured subset in the paper. -/
theorem rows_span (hn : 0 < n) (hq : 2*n-1 ≤ q) {t : Fin q → ℝ}
    (ht : Function.Injective t) :
    Submodule.span ℝ (Set.range (fun r => factor (unitRow n (t r)))) = space n := by
  have h := congrArg (Submodule.map (fill n)) (powers_span hn hq ht)
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top] at h
  simpa only [Function.comp_def, projector, space] using h

theorem measured_span (hm : 0 < m) (hn : 0 < n) {t : Fin (4*m*(n-1)+1) → ℝ}
    (ht : Function.Injective t) :
    Submodule.span ℝ (Set.range (fun r => factor (unitRow n (t r)))) = space n := by
  have h := Nat.mul_le_mul_right (n-1) (show 2 ≤ 4*m by omega)
  exact rows_span hn (by omega) ht

/-- Every direct bank with distinct nodes spans the entire Hankel space. -/
theorem direct_span (hm : 0 < m) (hn : 0 < n) {t : Direct.Row m n → ℝ}
    (ht : Function.Injective t) :
    Submodule.span ℝ (Set.range (fun r => factor (unitRow n (t r)))) = space n := by
  have hq : 2*n-1 ≤ directCount m n := by
    unfold directCount
    have h := Nat.mul_le_mul_right (n-1) (show 2 ≤ 2*m*(m+1) from
      (show 2 ≤ 2*m by omega).trans (Nat.le_mul_of_pos_right _ (by omega)))
    omega
  exact rows_span hn hq ht

theorem direct_dimension (hm : 0 < m) (hn : 0 < n) {t : Direct.Row m n → ℝ}
    (ht : Function.Injective t) :
    finrank ℝ (Submodule.span ℝ (Set.range (fun r => factor (unitRow n (t r))))) = 2*n-1 := by
  rw [direct_span hm hn ht, dimension]

/-- Starting at dimension three there is a nonzero symmetric blind direction.
Whether the covariance class permits perturbations in this direction depends
on that class. -/
theorem symmetric_blind (hn : 3 ≤ n) :
    ∃ A : Factors n, A ≠ 0 ∧ (∀ i j, A (i,j) = A (j,i)) ∧ A ∈ (space n)ᗮ := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let A : Factors n := EuclideanSpace.single (a,c) 1 + EuclideanSpace.single (c,a) 1 -
    EuclideanSpace.single (b,b) 2
  refine ⟨A,?_,?_,?_⟩
  · intro hz
    have h := congrArg (fun v : Factors n => v (a,c)) hz
    simp [A,EuclideanSpace.single_apply,a,b,c,Fin.ext_iff] at h
  · intro i j
    simp only [A,PiLp.sub_apply,PiLp.add_apply,EuclideanSpace.single_apply,Prod.mk.injEq]
    simp only [and_comm, add_comm]
  · apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    simp only [A,inner_sub_right,inner_add_right,EuclideanSpace.inner_single_right,
      starRingEnd_apply,star_trivial]
    change 1 * v ⟨2,by omega⟩ + 1 * v ⟨2,by omega⟩ - 2 * v ⟨2,by omega⟩ = 0
    ring

/-- Coordinates of a covariance operator in the standard basis. -/
def entries (A : Vec n →L[ℝ] Vec n) : Factors n :=
  (WithLp.equiv 2 _).symm fun ij => A (EuclideanSpace.single ij.2 1) ij.1

theorem pairing (A : Vec n →L[ℝ] Vec n) (v : Vec n) :
    ⟪factor v,entries A⟫ = ⟪v,A v⟫ := by
  have he : (∑ j, v j • EuclideanSpace.single j (1:ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have ha : A v = ∑ j, v j • A (EuclideanSpace.single j 1) := by
    simpa only [map_sum,map_smul] using (congrArg A he).symm
  rw [ha, inner_sum, inner_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right,inner_eq_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change v i * v j * A (EuclideanSpace.single j 1) i =
    v j * (v i * A (EuclideanSpace.single j 1) i)
  ring

variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω]

/-- A covariance perturbation orthogonal to the Hankel space leaves every
direct population feature unchanged at fixed dictionary and activation. -/
theorem invisible (M : Model Θ Ω m n) {θ u : Θ} (hD : M.D θ = M.D u) (hp : M.p θ = M.p u)
    (hcov : entries (M.cov θ) - entries (M.cov u) ∈ (space n)ᗮ)
    {c : ℝ} (hc : 0 ≤ c) (t : Direct.Row m n → ℝ) :
    Direct.bank M.law c t θ = Direct.bank M.law c t u := by
  let d := fun a r => M.noiseVar a (unitRow n (t r))
  have hmix : Direct.Projected M.law t M.D M.p d := fun a r => M.projection a _
  funext ⟨r,i⟩
  have he : d θ r = d u r := by
    have h : factor (unitRow n (t r)) ∈ space n := ⟨_,projector n (t r)⟩
    have hq := (Submodule.mem_orthogonal _ _).mp hcov _ h
    rw [inner_sub_right, pairing, pairing, sub_eq_zero] at hq
    exact NNReal.eq_iff.mpr hq
  rw [Direct.bank_eq hmix θ (M.activation θ) hc, Direct.bank_eq hmix u (M.activation u) hc,
    hD,hp,he]

theorem rows_invisible (M : Model Θ Ω m n) {θ u : Θ} (hD : M.D θ = M.D u) (hp : M.p θ = M.p u)
    (hcov : entries (M.cov θ) - entries (M.cov u) ∈ (space n)ᗮ)
    {c : ℝ} (hc : 0 < c) (t : Fin q → ℝ) :
    AnyRow.bank M c t θ = AnyRow.bank M c t u := by
  let d := fun a r => M.noiseVar a (unitRow n (t r))
  funext ⟨r,i⟩
  have he : d θ r = d u r := by
    have h : factor (unitRow n (t r)) ∈ space n := ⟨_,projector n (t r)⟩
    have hq := (Submodule.mem_orthogonal _ _).mp hcov _ h
    rw [inner_sub_right, pairing, pairing, sub_eq_zero] at hq
    exact NNReal.eq_iff.mpr hq
  dsimp only [d] at he
  rw [AnyRow.bank_eq M hc θ, AnyRow.bank_eq M hc u,
    hD,hp,he]

end Calibration.Hankel
