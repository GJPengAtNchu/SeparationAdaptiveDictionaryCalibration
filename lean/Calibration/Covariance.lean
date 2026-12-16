import Calibration.BothBanks
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Recovery of the covariance from tensor-bank features

The first conditional variance moment is the second moment of a scalar
projection of the observation. The tensor directions recover its entire
quadratic form. Polarization gives the mixed moments and, after removing
the identified source contribution, the unknown noise covariance.
-/
noncomputable section
namespace Calibration.Covariance

open MeasureTheory ProbabilityTheory Directions Independent Features Targets Tensor Set
open scoped NNReal RealInnerProductSpace

variable {m n k : ℕ}

theorem normal_moments (v : ℝ≥0) :
    (Integrable (fun x : ℝ => x) (gaussianReal 0 v) ∧ (∫ x : ℝ, x ∂gaussianReal 0 v) = 0) ∧
    Integrable (fun x : ℝ => x^2) (gaussianReal 0 v) ∧
    (∫ x : ℝ, x^2 ∂gaussianReal 0 v) = v := by
  have hmgf : mgf id (gaussianReal 0 v) = fun t => Real.exp ((v:ℝ)*t^2/2) := by
    funext t
    simpa using mgf_gaussianReal (show (gaussianReal 0 v).map id = gaussianReal 0 v from
      Measure.map_id) t
  have hi : integrableExpSet id (gaussianReal 0 v) = univ := by
    apply eq_univ_of_forall
    intro t
    by_contra hn
    have he : mgf id (gaussianReal 0 v) t = 0 := integral_undef hn
    rw [hmgf] at he
    exact (Real.exp_pos _).ne' he
  have h0 : (0:ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by simp [hi]
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => Real.exp ((v:ℝ)*x^2/2))
      (Real.exp ((v:ℝ)*t^2/2) * ((v:ℝ)*t)) t := by
    convert ((((hasDerivAt_id' t).pow 2).const_mul (v:ℝ)).div_const 2).exp using 1
    ring
  refine ⟨⟨?_,?_⟩,integrable_pow_of_mem_interior_integrableExpSet h0 2, ?_⟩
  · simpa using integrable_pow_of_mem_interior_integrableExpSet h0 1
  · have h := deriv_mgf_zero h0
    rw [hmgf, (hd 0).deriv] at h
    simpa using h.symm
  have he := iteratedDeriv_mgf_zero h0 2
  rw [hmgf, iteratedDeriv_succ, iteratedDeriv_one, funext (fun t => (hd t).deriv),
    ((hd 0).mul ((hasDerivAt_id' 0).const_mul (v:ℝ))).deriv] at he
  simpa using he.symm

theorem atoms_first {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (d : ℝ≥0) (a : Fin m → ℝ≥0) :
    (atoms p d a).moment 1 = d + p * ∑ i, (a i : ℝ) := by
  have hd (i : Fin m) : HasDerivAt (fun t : ℝ => Cumulants.psi p ((a i:ℝ)*t))
      (p * (a i:ℝ)) 0 := by
    have hn : 1-p+p*Real.exp ((a i:ℝ)*0) ≠ 0 := by simp
    simpa [Cumulants.psi] using
      (((((hasDerivAt_id' (0:ℝ)).const_mul (a i:ℝ)).exp.const_mul p).const_add (1-p)).log hn)
  have hk : HasDerivAt (Recurrence.K p d a) ((d:ℝ)+p*∑ i, (a i:ℝ)) 0 := by
    rw [Finset.mul_sum]
    exact ((hasDerivAt_id' 0).const_mul (d:ℝ) |>.congr_deriv (by simp)).add
      (HasDerivAt.sum (fun i _ => hd i))
  have hx := Recurrence.M_deriv (atoms p d a) 0 0
  rw [Recurrence.M_zero, funext (Recurrence.K_identity hp d a)] at hx
  have he := hx.unique hk.exp
  simpa [Recurrence.K, Cumulants.psi] using he

theorem mixture_second {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (d : ℝ≥0) (a : Fin m → ℝ≥0) :
    Integrable (fun x : ℝ => x^2) (mixture p d a) ∧
    (∫ x : ℝ, x^2 ∂mixture p d a) = (atoms p d a).moment 1 := by
  have hi (s : Finset (Fin m)) (_ : s ∈ Finset.univ) :=
    (normal_moments (variance d a s)).2.1.smul_measure
      (ENNReal.ofReal_ne_top (r := weight p s))
  refine ⟨integrable_finset_sum_measure.mpr hi, ?_⟩
  rw [mixture, integral_finset_sum_measure hi, Moments.Law.moment, atom_eval]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (weight_nonneg hp.1.le hp.2.le _),
    smul_eq_mul, (normal_moments _).2.2, pow_one]
  rfl

variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω]

theorem centered (M : Model Θ Ω m n) (θ : Θ) (v : Vec n) :
    Integrable (fun x : Vec n => ⟪v,x⟫) (M.law θ) ∧ (∫ x, ⟪v,x⟫ ∂M.law θ) = 0 := by
  let d := M.noiseVar θ v
  let a := Direct.squares v (M.D θ)
  have hi (s : Finset (Fin m)) (_ : s ∈ Finset.univ) :=
    (normal_moments (variance d a s)).1.1.smul_measure
      (ENNReal.ofReal_ne_top (r := weight (M.p θ) s))
  have hm : Measurable (fun x => ⟪v,x⟫) := (continuous_const.inner continuous_id).measurable
  have h : Integrable (fun x : ℝ => x) (mixture (M.p θ) d a) ∧
      (∫ x : ℝ, x ∂mixture (M.p θ) d a) = 0 := by
    refine ⟨integrable_finset_sum_measure.mpr hi, ?_⟩
    rw [mixture, integral_finset_sum_measure hi]
    exact Finset.sum_eq_zero fun i _ => by
      rw [integral_smul_measure, (normal_moments _).1.2, smul_zero]
  unfold d a at h
  have hc : Continuous (fun x : ℝ => x) := continuous_id
  rw [← M.projection θ v, integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable hc.aestronglyMeasurable] at h
  exact h

def total (M : Model Θ Ω m n) (θ : Θ) : Vec n →L[ℝ] Vec n :=
  M.cov θ + M.p θ • ∑ i, (innerSL ℝ (M.D θ i)).smulRight (M.D θ i)

theorem total_eval (M : Model Θ Ω m n) (θ : Θ) (v : Vec n) :
    ⟪v,total M θ v⟫ = ⟪v,M.cov θ v⟫ + M.p θ * ∑ i, ⟪v,M.D θ i⟫^2 := by
  simp only [total, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, inner_add_right, inner_sum, real_inner_smul_right,
    ContinuousLinearMap.smulRight_apply, innerSL_apply]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (M.D θ i), sq]

theorem projected_second (M : Model Θ Ω m n) (θ : Θ) (v : Vec n) :
    Integrable (fun x : Vec n => ⟪v,x⟫^2) (M.law θ) ∧
    (∫ x, ⟪v,x⟫^2 ∂M.law θ) = ⟪v,total M θ v⟫ := by
  have h := mixture_second (M.activation θ) (M.noiseVar θ v) (Direct.squares v (M.D θ))
  have hm : Measurable (fun x => ⟪v,x⟫) := (continuous_const.inner continuous_id).measurable
  have hc : Continuous (fun x : ℝ => x^2) := continuous_id.pow 2
  rw [← M.projection θ v, atoms_first (M.activation θ),
    integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable hc.aestronglyMeasurable] at h
  rw [total_eval]
  exact h

def entries (A : Vec n →L[ℝ] Vec n) : Factors n :=
  (WithLp.equiv 2 _).symm fun r => ⟪EuclideanSpace.single r.1 (1:ℝ),
    A (EuclideanSpace.single r.2 (1:ℝ))⟫

theorem quadratic (A : Vec n →L[ℝ] Vec n) (v : Vec n) :
    ⟪tensorPower 1 (factor v), tensorPower 1 (entries A)⟫ = ⟪v,A v⟫ := by
  have hs : ∑ i, v i • EuclideanSpace.single i (1:ℝ) = v := by
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v
  rw [tensor_inner, pow_one, inner_eq_sum, Fintype.sum_prod_type]
  conv_rhs => rw [← hs, map_sum, sum_inner]
  simp only [map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change v i * v j * ⟪EuclideanSpace.single i (1:ℝ), A (EuclideanSpace.single j (1:ℝ))⟫ = _
  ring

theorem quadratic_bound {t : TensorBank.Row m n → ℝ}
    (ht : Function.Injective t) (hz : ∀ i, 0 < t i) (v : Vec (n+1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : Vec (n+1) →L[ℝ] Vec (n+1)) (δ : ℝ), 0 ≤ δ →
      (∀ i, |⟪tensorUnit n m (t i), A (tensorUnit n m (t i))⟫| ≤ δ) →
      |⟪v, A v⟫| ≤ K * δ := by
  have hinj : Function.Injective (coord (n+1) 1) :=
    Subtype.val_injective.comp (orderIndex _ _).injective
  have hdeg : ∀ i, ∑ l, coord (n+1) 1 i l = 2*1 := by
    intro i
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp (orderIndex (n+1) 1 i).property
    simp only [coord, ← hf]
    exact orders_degree f
  obtain ⟨L, hL, _⟩ := tensor_left_inverse (by omega : 2*1 ≤ 4*m+2)
    (coord (n+1) 1) hinj hdeg t ht hz
  let a := fun i => ∏ l, (v l)^coord (n+1) 1 i l
  refine ⟨(∑ i, |a i|) * ‖L‖, by positivity, ?_⟩
  intro A δ hδ h
  let T := tensorPower 1 (entries A)
  let y := fun i => ⟪tensorUnit n m (t i), A (tensorUnit n m (t i))⟫
  have hy : ‖y‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).mpr fun i => by
    rw [Real.norm_eq_abs]; exact h i
  have he : L y = coefficient T := by
    specialize hL (coefficient T)
    simp only [polynomial_decomposition, T, quadratic] at hL
    exact hL
  rw [← quadratic, ← polynomial_decomposition, mul_assoc, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  change |coefficient T i| ≤ _
  rw [← he, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans ((L.le_opNorm y).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))

variable (M : Model Θ Ω (k+1) (n+1))
    {t : TensorBank.Row (k+1) n → ℝ} {c : ℝ}

theorem projected (t : TensorBank.Row (k+1) n → ℝ) :
    TensorBank.Projected M.law t M.D M.p
      (fun θ r => M.noiseVar θ (tensorUnit n (k+1) (t r))) :=
  fun θ _ => M.projection θ _

/-- All second moments along fixed directions are Lipschitz in the
tensor-bank means. This step does not require inverting the dictionary. -/
theorem second_stability (hc : 0 < c) (ht : Function.Injective t)
    (hz : ∀ i, 0 < t i) (v : Vec (n+1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ u, |⟪v,total M θ v⟫ - ⟪v,total M u v⟫| ≤
      K * dist (TensorBank.bank M.law c t θ) (TensorBank.bank M.law c t u) := by
  let H := 1 + |M.Λ| + ((k+1:ℕ):ℝ) * M.G^2
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨L,hL,hl⟩ := Variance.moment_lift hc hH (2^(k+1)) 1
  obtain ⟨K,hK,hk⟩ := quadratic_bound ht hz v
  refine ⟨K*L, by positivity, ?_⟩
  intro θ u
  rw [← inner_sub_right, ← ContinuousLinearMap.sub_apply, mul_assoc]
  apply hk _ _ (mul_nonneg hL dist_nonneg)
  intro i
  let w := tensorUnit n (k+1) (t i)
  let d := fun x => M.noiseVar x w
  let a := fun x => TensorBank.squares w (M.D x)
  have hdir (x : Θ) : (d x:ℝ) + ∑ j, (a x j:ℝ) ≤ H := by
    apply TensorBank.variance_bound (β:=0) _ (M.row_bound x w (tensorUnit_norm _ _ _))
    intro j
    refine ⟨(a x j).coe_nonneg, ?_⟩
    have h := abs_real_inner_le_norm w (M.D x j)
    rw [show ‖w‖ = 1 from tensorUnit_norm _ _ _,one_mul] at h
    change ⟪w,M.D x j⟫^2 ≤ M.G^2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.trans (M.gains x j).2) _
  let X := fun x => (⟨M.p x,d x,a x,M.activation x,hdir x⟩ : Recurrence.Direction (k+1) H)
  have hq (x : Θ) : ⟪w,total M x w⟫ = (Recurrence.law (X x)).moment 1 := by
    rw [total_eval]
    exact (atoms_first (M.activation x) (d x) (a x)).symm
  rw [ContinuousLinearMap.sub_apply, inner_sub_right, hq, hq]
  exact hl _ _ (Recurrence.law_bounded (X θ)) (Recurrence.law_bounded (X u))
    _ dist_nonneg (TensorBank.bank_close (projected M t) hc.le (M.activation θ) (M.activation u) i)

/-- Polarization in the observation law. -/
theorem polarized (θ : Θ) (x y : Vec (n+1)) :
    4 * (∫ z, ⟪x,z⟫ * ⟪y,z⟫ ∂M.law θ) =
      ⟪x+y,total M θ (x+y)⟫ - ⟪x-y,total M θ (x-y)⟫ := by
  obtain ⟨h₁,h₁'⟩ := projected_second M θ (x+y)
  obtain ⟨h₂,h₂'⟩ := projected_second M θ (x-y)
  rw [← h₁', ← h₂', ← integral_sub h₁ h₂, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by dsimp only; rw [inner_add_left, inner_sub_left]; ring

/-- Covariance in any two linear coordinates, including models where the noise
vanishes on part of the ambient space. The means vanish by `centered`. -/
theorem identity (θ : Θ) (x y : Vec (n+1)) :
    Integrable (fun z => ⟪x,z⟫ * ⟪y,z⟫) (M.law θ) ∧
    (∫ z, ⟪x,z⟫ * ⟪y,z⟫ ∂M.law θ) =
      ⟪x,M.cov θ y⟫ + M.p θ * ∑ i, ⟪x,M.D θ i⟫ * ⟪y,M.D θ i⟫ := by
  constructor
  · have h := ((projected_second M θ (x+y)).1.sub (projected_second M θ (x-y)).1).div_const 4
    refine h.congr (ae_of_all _ fun z => ?_)
    dsimp only [Pi.sub_apply]
    rw [inner_add_left, inner_sub_left]
    ring
  · have he := polarized M θ x y
    rw [total_eval, total_eval, map_add, map_sub, inner_add_left, inner_sub_left,
      inner_add_right, inner_add_right, inner_sub_right, inner_sub_right,
      M.symmetric θ y x] at he
    have hsum :
        (∑ i, ⟪x+y,M.D θ i⟫^2) - (∑ i, ⟪x-y,M.D θ i⟫^2) =
        4 * ∑ i, ⟪x,M.D θ i⟫ * ⟪y,M.D θ i⟫ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_add_left, inner_sub_left]
      ring
    linarith [congrArg (fun t => M.p θ * t) hsum]

/-- The covariance identity in Section 7, stated with both means subtracted. -/
theorem centered_identity (θ : Θ) (x y : Vec (n+1)) :
    (∫ z, (⟪x,z⟫ - ∫ w, ⟪x,w⟫ ∂M.law θ) * (⟪y,z⟫ - ∫ w, ⟪y,w⟫ ∂M.law θ) ∂M.law θ) =
      ⟪x,M.cov θ y⟫ + M.p θ * ∑ i, ⟪x,M.D θ i⟫ * ⟪y,M.D θ i⟫ := by
  simp only [(centered M θ x).2, (centered M θ y).2, sub_zero]
  exact (identity M θ x y).2

theorem mixed_stability (hc : 0 < c) (ht : Function.Injective t)
    (hz : ∀ i, 0 < t i) (x y : Vec (n+1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ u,
      |(∫ z, ⟪x,z⟫ * ⟪y,z⟫ ∂M.law θ) - (∫ z, ⟪x,z⟫ * ⟪y,z⟫ ∂M.law u)| ≤
      K * dist (TensorBank.bank M.law c t θ) (TensorBank.bank M.law c t u) := by
  obtain ⟨K,hK,hk⟩ := second_stability M hc ht hz (x+y)
  obtain ⟨L,hL,hl⟩ := second_stability M hc ht hz (x-y)
  refine ⟨(K+L)/4,by positivity,fun θ u => ?_⟩
  rw [abs_le]
  have h₁ := abs_le.mp (hk θ u)
  have h₂ := abs_le.mp (hl θ u)
  constructor <;> linarith [polarized M θ x y, polarized M u x y]

variable [Nonempty Θ] [CompactSpace Θ]

/-- Tensor-bank population means identify all nuisance parameters and
the dictionary up to signs and permutations. -/
theorem identification (hc : 0 < c) (ht : Function.Injective t) (hz : ∀ i, 0 < t i)
    {θ u : Θ} (he : TensorBank.bank M.law c t θ = TensorBank.bank M.law c t u) :
    M.p θ = M.p u ∧ M.cov θ = M.cov u ∧
      ∃ π : Equiv.Perm (Fin (k+1)), ∀ i, M.D θ i = M.D u (π i) ∨ M.D θ i = -M.D u (π i) := by
  obtain ⟨_,_,ha⟩ := TensorBank.activation
    (isCompact_range M.activation_continuous) (Set.range_nonempty M.p)
    (Set.range_subset_iff.mpr M.activation) (Nat.succ_pos _) (by have := M.hn; omega)
    M.hg hc ht hz M.gains (fun _ => Set.mem_range_self _)
    (fun x r => M.row_bound x _ (tensorUnit_norm n (k+1) (t r))) (projected M t)
  have hp := ha θ u
  rw [he, dist_self, mul_zero] at hp
  have heq := sub_eq_zero.mp (abs_nonpos_iff.mp hp)
  obtain ⟨_,_,hi⟩ := BothBanks.tensor_inverse M hc ht hz
  have hh := hi.holder θ u
  rw [he, dist_self, Real.zero_rpow (by positivity : 1/((k+1:ℕ):ℝ) ≠ 0), mul_zero] at hh
  have hfac : factorMultiset (M.D θ) = factorMultiset (M.D u) :=
    dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  obtain ⟨π,hπ⟩ := (factor_multiset_eq_iff M.hg (fun i => (M.gains θ i).1)
    (fun i => (M.gains u i).1)).mp hfac
  refine ⟨heq,?_,π,hπ⟩
  have hq (v : Vec (n+1)) : ⟪v,M.cov θ v⟫ = ⟪v,M.cov u v⟫ := by
    obtain ⟨_,_,h⟩ := second_stability M hc ht hz v
    specialize h θ u
    have hs : (∑ i, ⟪v,M.D θ i⟫^2) = ∑ i, ⟪v,M.D u i⟫^2 := by
      refine Fintype.sum_equiv π _ _ fun i => ?_
      rcases hπ i with hx | hx <;> simp [hx, inner_neg_right]
    rw [he, dist_self, mul_zero, total_eval, total_eval, heq, hs] at h
    exact add_right_cancel (sub_eq_zero.mp (abs_nonpos_iff.mp h))
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro x
  have h := hq (x+y)
  simp only [map_add, inner_add_left, inner_add_right] at h
  linarith [hq x,hq y,M.symmetric θ x y,M.symmetric u x y]

end Calibration.Covariance
