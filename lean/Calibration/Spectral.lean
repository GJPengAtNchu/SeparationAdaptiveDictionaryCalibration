import Calibration.Directions

/-!
# Common spectral estimates and the Gaussian mixture floor

The operators are in the fixed whitened coordinates. The compact parameter
space can be a closed interval, and the finite index type the activation
subsets. Neither the whitening map nor the density representation is inferred
from the observation law here.
-/
noncomputable section
namespace Calibration.Spectral
open Set Metric
open scoped RealInnerProductSpace

variable {E B ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace B] [CompactSpace B]

private theorem margin {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : ℝ × X → ℝ) (hf : Continuous f) (h : ∀ x, 0 < f (0,x)) :
    ∃ S c : ℝ, 0 < S ∧ 0 < c ∧ ∀ s : ℝ, |s| ≤ S → ∀ x, c ≤ f (s,x) := by
  obtain ⟨d, hd, hd'⟩ := isCompact_univ.exists_forall_le'
    (f := fun x => f (0,x)) (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun x _ => h x)
  obtain ⟨u, v, hu, _, hu', hv', hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℝ))) (isCompact_univ (X := X))
    (isOpen_lt (continuous_const (y := d/2)) hf) (by
      rintro ⟨s,x⟩ ⟨hs,hx⟩
      change s = 0 at hs
      subst s
      exact (half_lt_self hd).trans_le (hd' x hx))
  obtain ⟨S,hS,hSu⟩ := nhds_basis_closedBall.mem_iff.mp
    (hu.mem_nhds (hu' (mem_singleton (0:ℝ))))
  refine ⟨S, d/2, hS, by positivity, fun s hs x => ?_⟩
  have hs' : s ∈ closedBall 0 S := by simpa [mem_closedBall, Real.dist_eq] using hs
  exact le_of_lt (hsub (a := (s,x)) ⟨hSu hs', hv' (mem_univ _)⟩)

variable [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]

/-- At zero, each component is positive definite and bounded by the
identity, and the distinguished component is the identity. The constants
and the radius are simultaneous over every direction and every component. -/
theorem common (M : ℝ → B → ι → E →L[ℝ] E) (i₀ : ι)
    (hc : Continuous (fun p : ℝ × B × ι => M p.1 p.2.1 p.2.2))
    (hpos : ∀ b i x, x ≠ 0 → 0 < ⟪x,M 0 b i x⟫)
    (hupper : ∀ b i x, ⟪x,M 0 b i x⟫ ≤ ‖x‖^2)
    (hid : ∀ b, M 0 b i₀ = ContinuousLinearMap.id ℝ E) :
    ∃ S c : ℝ, 0 < S ∧ 0 < c ∧ ∀ s : ℝ, |s| ≤ S → ∀ b x,
      (∀ i, c * ‖x‖^2 ≤ ⟪x,M s b i x⟫ ∧ ⟪x,M s b i x⟫ ≤ 5/4 * ‖x‖^2) ∧
      3/4 * ‖x‖^2 ≤ ⟪x,M s b i₀ x⟫ := by
  classical
  let U := sphere (0:E) 1
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := B × ι × U
  let a : ι → ℝ := fun i => if i = i₀ then 3/4 else 0
  have ha : Continuous a := continuous_of_discreteTopology
  let Q := fun p : ℝ × X => ⟪p.2.2.2.val, M p.1 p.2.1 p.2.2.1 p.2.2.2.val⟫
  have hQ : Continuous Q := by
    have hx : Continuous (fun p : ℝ × X => p.2.2.2.val) :=
      continuous_subtype_val.comp continuous_snd.snd.snd
    exact hx.inner ((hc.comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk continuous_snd.snd.fst))).clm_apply hx)
  obtain ⟨S,c,hS,hd,h⟩ := margin (X := X)
    (fun p => min (Q p - a p.2.2.1) (5/4 - Q p))
    ((hQ.sub (ha.comp continuous_snd.snd.fst)).min (continuous_const.sub hQ)) (by
      rintro ⟨b,i,u⟩
      have hu : ‖u.val‖ = 1 := by simp [U]
      change 0 < min (⟪u.val, M 0 b i u.val⟫ - a i) (5/4 - ⟪u.val, M 0 b i u.val⟫)
      apply lt_min
      · apply sub_pos.mpr
        by_cases hi : i = i₀
        · subst i
          simp [a, hid, real_inner_self_eq_norm_sq, hu]
          norm_num
        · simpa [a,hi] using hpos b i u.val (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
      · have hu' := hupper b i u.val
        rw [hu] at hu'
        linarith)
  refine ⟨S,c,hS,hd,fun s hs b x => ?_⟩
  have all (i : ι) : (c + a i) * ‖x‖^2 ≤ ⟪x,M s b i x⟫ ∧
      ⟪x,M s b i x⟫ ≤ 5/4 * ‖x‖^2 := by
    by_cases hx : x = 0
    · simp [hx]
    have hp := norm_pos_iff.mpr hx
    let u : U := ⟨‖x‖⁻¹ • x, by
      rw [show U = sphere (0:E) 1 from rfl, mem_sphere, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']⟩
    have hux : ‖x‖ • u.val = x := smul_inv_smul₀ hp.ne' _
    have heq : ⟪x,M s b i x⟫ = ⟪u.val,M s b i u.val⟫ * ‖x‖^2 := by
      calc
        _ = ⟪‖x‖ • u.val,M s b i (‖x‖ • u.val)⟫ := by rw [hux]
        _ = _ := by rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    have hv := le_min_iff.mp (h s hs (b,i,u))
    change c ≤ ⟪u.val,M s b i u.val⟫ - a i ∧ c ≤ 5/4 - ⟪u.val,M s b i u.val⟫ at hv
    rw [heq]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith [hv.1]) (sq_nonneg _),
      mul_le_mul_of_nonneg_right (by linarith [hv.2]) (sq_nonneg _)⟩
  constructor
  · intro i
    have hai : 0 ≤ a i := by unfold a; split <;> norm_num
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hai)
      (sq_nonneg _)) (all i).1, (all i).2⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by simp [a, hd.le]) (sq_nonneg _)) (all i₀).1

/-- Coercivity gives invertibility in finite dimension. -/
theorem invertible {A : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ ⟪x,A x⟫) : A.IsInvertible := by
  have hi : Function.Injective A.toLinearMap := by
    intro x y hxy
    change A x = A y at hxy
    by_contra hne
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hx := hl (x-y)
    rw [map_sub, hxy, sub_self, inner_zero_right] at hx
    exact not_lt.mpr hx (by positivity)
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap
    ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv, rfl⟩

/-- The all-active precision is bounded above using only coercivity. -/
theorem precision_upper {A : E →L[ℝ] E} (hl : ∀ x, 3/4 * ‖x‖^2 ≤ ⟪x,A x⟫)
    (z : E) : ⟪z,A.inverse z⟫ ≤ 4/3 * ‖z‖^2 := by
  have hi := invertible (by norm_num : (0:ℝ) < 3/4) hl
  let x := A.inverse z
  have hz : A x = z := (hi.inverse_apply_eq.mp rfl).symm
  have hx := hl x
  rw [hz] at hx
  have hcs := (le_abs_self _).trans (abs_real_inner_le_norm x z)
  change ⟪z,x⟫ ≤ _
  rw [real_inner_comm]
  nlinarith [sq_nonneg (3*‖x‖-4*‖z‖)]

/-- The uniform covariance cap yields the tail exponent for each density. -/
theorem precision_lower {A : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ ⟪x,A x⟫) (hu : ∀ x, ⟪x,A x⟫ ≤ 5/4 * ‖x‖^2)
    (hsym : ∀ x y, ⟪x,A y⟫ = ⟪A x,y⟫)
    (z : E) : 4/5 * ‖z‖^2 ≤ ⟪z,A.inverse z⟫ := by
  have hi := invertible hc hl
  let x := A.inverse z
  have hz : A x = z := (hi.inverse_apply_eq.mp rfl).symm
  have hx := (show 0 ≤ c * ‖x - (4/5:ℝ) • z‖^2 from by positivity).trans
    (hl (x - (4/5:ℝ) • z))
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, hsym x z, hz, real_inner_self_eq_norm_sq, real_inner_comm z x] at hx
  change _ ≤ ⟪z,x⟫
  linarith [hu z]

/-- The ordinary centred Gaussian formula, to be used for positive definite A. -/
def gaussian (A : E →L[ℝ] E) (z : E) : ℝ :=
  (1 / Real.sqrt ((2 * Real.pi) ^ Module.finrank ℝ E * A.det)) *
    Real.exp (-⟪z,A.inverse z⟫/2)

omit [FiniteDimensional ℝ E] in
/-- Near the collapsed all-active covariance, compactness and continuity
bound the determinant on both sides of one. -/
theorem det_window (M : ℝ → B → E →L[ℝ] E)
    (hc : Continuous (fun p : ℝ × B => M p.1 p.2))
    (hid : ∀ b, M 0 b = ContinuousLinearMap.id ℝ E) :
    ∃ S : ℝ, 0 < S ∧ ∀ s : ℝ, |s| ≤ S → ∀ b, 0 < (M s b).det ∧ (M s b).det ≤ 2 := by
  have hd : Continuous (fun p : ℝ × B => (M p.1 p.2).det) :=
    ContinuousLinearMap.continuous_det.comp hc
  obtain ⟨S,c,hS,hd',h⟩ := margin (X := B)
    (fun p => min (M p.1 p.2).det (2 - (M p.1 p.2).det))
    (hd.min (continuous_const.sub hd)) (by
      intro b
      have h0 : (M 0 b).det = 1 := by
        rw [hid]
        exact map_one (LinearMap.det : (E →ₗ[ℝ] E) →* ℝ)
      simp [h0])
  refine ⟨S,hS,fun s hs b => ?_⟩
  have h' := le_min_iff.mp (h s hs b)
  exact ⟨hd'.trans_le h'.1,by linarith [h'.2]⟩

omit [TopologicalSpace ι] [DiscreteTopology ι] in
/-- A single summand with positive weight and bounded precision supplies
the lower envelope of the whole mixture. -/
theorem mixture_floor (A : ι → E →L[ℝ] E) (w : ι → ℝ) (i₀ : ι)
    (hw : ∀ i, 0 ≤ w i)
    (hl : ∀ x, 3/4 * ‖x‖^2 ≤ ⟪x,A i₀ x⟫)
    (hd : 0 < (A i₀).det ∧ (A i₀).det ≤ 2) (z : E) :
    (w i₀ * (1 / Real.sqrt ((2*Real.pi)^Module.finrank ℝ E * 2))) *
      Real.exp (-2 * ‖z‖^2 / 3) ≤ ∑ i, w i * gaussian (A i) z := by
  have hp : 0 < (2*Real.pi)^Module.finrank ℝ E := by positivity
  have hnorm := one_div_le_one_div_of_le (Real.sqrt_pos_of_pos (mul_pos hp hd.1))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd.2 hp.le))
  have hexp : Real.exp (-2 * ‖z‖^2 / 3) ≤ Real.exp (-⟪z,(A i₀).inverse z⟫/2) :=
    Real.exp_le_exp.mpr (by linarith [precision_upper hl z])
  calc
    _ ≤ w i₀ * gaussian (A i₀) z := by
      rw [gaussian, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hnorm hexp (Real.exp_pos _).le (by positivity)) (hw _)
    _ ≤ _ := Finset.single_le_sum (f := fun i => w i * gaussian (A i) z)
      (fun i _ => mul_nonneg (hw i) (by unfold gaussian; positivity)) (Finset.mem_univ _)

/-- Uniform floor in the form used by AngularLower.DensityInput, for
a finite Gaussian mixture with continuous covariance paths. -/
theorem uniform_floor (M : ℝ → B → ι → E →L[ℝ] E) (i₀ : ι) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₀ : 0 < w i₀)
    (hc : Continuous (fun p : ℝ × B × ι => M p.1 p.2.1 p.2.2))
    (hpos : ∀ b i x, x ≠ 0 → 0 < ⟪x,M 0 b i x⟫)
    (hupper : ∀ b i x, ⟪x,M 0 b i x⟫ ≤ ‖x‖^2)
    (hid : ∀ b, M 0 b i₀ = ContinuousLinearMap.id ℝ E) :
    ∃ S L : ℝ, 0 < S ∧ 0 < L ∧ ∀ s : ℝ, |s| ≤ S → ∀ b z,
      L * Real.exp (-2 * ‖z‖^2 / 3) ≤ ∑ i, w i * gaussian (M s b i) z := by
  obtain ⟨S,c,hS,_,h⟩ := common M i₀ hc hpos hupper hid
  obtain ⟨S',hS',h'⟩ := det_window (fun s b => M s b i₀)
    (hc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))) hid
  refine ⟨min S S', w i₀ * (1 / Real.sqrt ((2*Real.pi)^Module.finrank ℝ E * 2)),
    by positivity, by positivity, fun s hs b z => ?_⟩
  exact mixture_floor (M s b) w i₀ hw (fun x => (h s (le_min_iff.mp hs).1 b x).2)
    (h' s (le_min_iff.mp hs).2 b) z

def weight {m : ℕ} (p : ℝ) (A : Finset (Fin m)) : ℝ :=
  p^A.card * (1-p)^(m-A.card)

/-- On a compact interval of root perturbations the Bernoulli subset
mixture obeys the required density floor, after reducing the scale. -/
theorem bernoulli_floor {m : ℕ} {H p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (M : ℝ → ℝ → Finset (Fin m) → E →L[ℝ] E)
    (hc : ∀ i, Continuous (fun a : ℝ × Icc (0:ℝ) H => M a.1 a.2.val i))
    (hpos : ∀ b ∈ Icc (0:ℝ) H, ∀ i x, x ≠ 0 → 0 < ⟪x,M 0 b i x⟫)
    (hupper : ∀ b ∈ Icc (0:ℝ) H, ∀ i x, ⟪x,M 0 b i x⟫ ≤ ‖x‖^2)
    (hid : ∀ b ∈ Icc (0:ℝ) H, M 0 b Finset.univ = ContinuousLinearMap.id ℝ E) :
    ∃ S L : ℝ, 0 < S ∧ 0 < L ∧ ∀ s ∈ Ioc (0:ℝ) S, ∀ b ∈ Icc (0:ℝ) H, ∀ z,
      L * Real.exp (-2 * ‖z‖^2 / 3) ≤ ∑ i, weight p i * gaussian (M s b i) z := by
  letI : TopologicalSpace (Finset (Fin m)) := ⊥
  letI : DiscreteTopology (Finset (Fin m)) := ⟨rfl⟩
  have hw (i : Finset (Fin m)) : 0 < weight p i :=
    mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)
  have hmc : Continuous (fun a : ℝ × Icc (0:ℝ) H × Finset (Fin m) =>
      M a.1 a.2.1.val a.2.2) := by
    refine continuous_iff_continuousAt.mpr (fun x => ?_)
    apply ((hc x.2.2).comp (continuous_fst.prodMk continuous_snd.fst)).continuousAt.congr_of_eventuallyEq
    have hpr : ContinuousAt (fun a : ℝ × Icc (0:ℝ) H × Finset (Fin m) => a.2.2) x :=
      continuous_snd.snd.continuousAt
    filter_upwards [hpr.preimage_mem_nhds ((isOpen_discrete {x.2.2}).mem_nhds (mem_singleton _))] with a ha
    change a.2.2 = x.2.2 at ha
    exact congrArg (M a.1 a.2.1.val) ha
  obtain ⟨S,L,hS,hL,h⟩ := uniform_floor (fun s (b : Icc (0:ℝ) H) => M s b.val)
    Finset.univ (weight p) (fun i => (hw i).le) (hw _) hmc
    (fun b => hpos b.val b.property) (fun b => hupper b.val b.property)
    (fun b => hid b.val b.property)
  exact ⟨S,L,hS,hL,fun s hs b hb => h s (by rw [abs_of_pos hs.1]; exact hs.2) ⟨b,hb⟩⟩


variable {m : ℕ}

/-- A subset covariance in the common whitened coordinates. -/
def covariance (N : E →L[ℝ] E) (d : Fin m → E) (A : Finset (Fin m)) : E →L[ℝ] E :=
  N + ∑ i ∈ A, (innerSL ℝ (d i)).smulRight (d i)

omit [FiniteDimensional ℝ E] in
theorem covariance_form (N : E →L[ℝ] E) (d : Fin m → E) (A : Finset (Fin m)) (x : E) :
    ⟪x,covariance N d A x⟫ = ⟪x,N x⟫ + ∑ i ∈ A, ⟪x,d i⟫^2 := by
  rw [covariance, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    inner_add_right, inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply, real_inner_smul_right,
    real_inner_comm x (d i), sq]

omit [FiniteDimensional ℝ E] in
theorem covariance_continuous {X : Type*} [TopologicalSpace X] (N : E →L[ℝ] E)
    {d : X → Fin m → E} (hd : ∀ i, Continuous (fun a => d a i)) (A : Finset (Fin m)) :
    Continuous (fun a => covariance N (d a) A) := by
  unfold covariance
  apply continuous_const.add
  apply continuous_finset_sum
  intro i _
  exact ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
    ((innerSL ℝ).continuous.comp (hd i))).clm_apply (hd i)

/-- The all-active identity plus positive noise are enough for a continuous
dictionary path. No separate bounds on any subset covariance are assumed. -/
theorem dictionary_floor {H p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (N : E →L[ℝ] E) (hN : ∀ x, x ≠ 0 → 0 < ⟪x,N x⟫)
    (d : ℝ → ℝ → Fin m → E)
    (hc : ∀ i, Continuous (fun a : ℝ × Icc (0:ℝ) H => d a.1 a.2.val i))
    (hid : ∀ b ∈ Icc (0:ℝ) H, covariance N (d 0 b) Finset.univ = ContinuousLinearMap.id ℝ E) :
    ∃ S L : ℝ, 0 < S ∧ 0 < L ∧ ∀ s ∈ Ioc (0:ℝ) S, ∀ b ∈ Icc (0:ℝ) H, ∀ z,
      L * Real.exp (-2 * ‖z‖^2 / 3) ≤
        ∑ i, weight p i * gaussian (covariance N (d s b) i) z := by
  apply bernoulli_floor hp hp' (fun s b => covariance N (d s b))
    (covariance_continuous N (d := fun a : ℝ × Icc (0:ℝ) H => d a.1 a.2.val) hc) _ _ hid
  · intro b _ A x hx
    rw [covariance_form]
    exact add_pos_of_pos_of_nonneg (hN x hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro b hb A x
    have heq := covariance_form N (d 0 b) Finset.univ x
    rw [hid b hb, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at heq
    rw [covariance_form, heq]
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _))

/-- Whitened angular dictionary. The vectors u and v denote the images of
the first two axes under the common whitening map, including the fixed gain. -/
def angular (u v : E) (x : ℝ → Fin m → ℝ) (s b : ℝ) (i : Fin m) : E :=
  Real.cos (s * x b i) • u + Real.sin (s * x b i) • v

theorem angular_floor {H p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (N : E →L[ℝ] E) (hN : ∀ x, x ≠ 0 → 0 < ⟪x,N x⟫)
    (u v : E) (x : ℝ → Fin m → ℝ)
    (hx : ∀ i, ContinuousOn (fun b => x b i) (Icc 0 H))
    (hid : covariance N (fun _ : Fin m => u) Finset.univ = ContinuousLinearMap.id ℝ E) :
    ∃ S L : ℝ, 0 < S ∧ 0 < L ∧ ∀ s ∈ Ioc (0:ℝ) S, ∀ b ∈ Icc (0:ℝ) H, ∀ z,
      L * Real.exp (-2 * ‖z‖^2 / 3) ≤
        ∑ i, weight p i * gaussian (covariance N (angular u v x s b) i) z := by
  apply dictionary_floor hp hp' N hN (angular u v x)
  · intro i
    have hθ : Continuous (fun a : ℝ × Icc (0:ℝ) H => a.1 * x a.2.val i) :=
      continuous_fst.mul ((continuousOn_iff_continuous_restrict.mp (hx i)).comp continuous_snd)
    exact ((Real.continuous_cos.comp hθ).smul continuous_const).add ((Real.continuous_sin.comp hθ).smul continuous_const)
  · intro b _
    have heq : angular u v x 0 b = fun _ => u := by ext; simp [angular]
    rw [heq, hid]

end Calibration.Spectral
