import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-!
# Two-point testing for dictionary calibration

Section 5 uses two probability measures on the entire sample space. The arguments here
apply on arbitrary measurable spaces with metric targets. They do not assume densities or
a finite observation alphabet. The meet of two measures is the common submeasure
represented by the pointwise minimum of their densities in the paper.

The angular construction and its product-law total variation bound are separate inputs.
-/

noncomputable section
open MeasureTheory Set

namespace Calibration.Testing

variable {Ω T : Type*} [MeasurableSpace Ω] [PseudoMetricSpace T]

/-- The paper's normalization of total variation, with the supremum over measurable events. -/
def tv (P Q : Measure Ω) : ℝ :=
  sSup {d : ℝ | ∃ E : Set Ω, MeasurableSet E ∧ d = |P.real E - Q.real E|}

variable {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem event_le_tv {E : Set Ω} (hE : MeasurableSet E) :
    |P.real E - Q.real E| ≤ tv P Q := by
  apply le_csSup _ (show |P.real E - Q.real E| ∈
    {d : ℝ | ∃ A : Set Ω, MeasurableSet A ∧ d = |P.real A - Q.real A|} from ⟨E, hE, rfl⟩)
  refine ⟨1, ?_⟩
  rintro d ⟨A, _, rfl⟩
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
      (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

/-- A sufficient overlap bound for the two-point method. The infimum formula for the
measure meet ranges over *all* sets, so we first enlarge each set to a measurable hull. -/
theorem overlap_lower (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    1 - tv P Q ≤ (P ⊓ Q).real univ := by
  haveI : IsFiniteMeasure (P ⊓ Q) := isFiniteMeasure_of_le P inf_le_left
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
    Measure.inf_apply MeasurableSet.univ]
  apply le_sInf
  rintro z ⟨A, rfl⟩
  rw [inter_univ, inter_univ, ENNReal.ofReal_le_iff_le_toReal (by finiteness),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change 1 - tv P Q ≤ P.real A + Q.real Aᶜ
  have he := measurableSet_toMeasurable P A
  have ht := (abs_sub_le_iff.mp (event_le_tv (P := P) (Q := Q) he)).2
  have hP : P.real (toMeasurable P A) = P.real A := by
    simp only [measureReal_def, measure_toMeasurable]
  have hQ : Q.real (toMeasurable P A)ᶜ ≤ Q.real Aᶜ :=
    measureReal_mono (compl_subset_compl.mpr (subset_toMeasurable P A))
  rw [measureReal_compl he, measureReal_univ_eq_one] at hQ
  linarith

/-- A pair of individually covered events must intersect often under the second law. -/
theorem coverage_intersection {A B : Set Ω} {α : ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hP : 1 - α ≤ P.real A) (hQ : 1 - α ≤ Q.real B) :
    max (1 - 2 * α - tv P Q) 0 ≤ Q.real (A ∩ B) := by
  refine max_le ?_ measureReal_nonneg
  have h := (abs_sub_le_iff.mp (event_le_tv (P := P) (Q := Q) hA)).1
  have hsum := measureReal_union_add_inter (μ := Q) (s := A) hB
  have htotal : Q.real (A ∪ B) ≤ 1 := measureReal_le_one
  linarith

/-- Equation 'eq:honesty-lower', including the positive part and the empty-set case. -/
theorem confidence_diameter (C : Ω → Set T) (x y : T) {α : ℝ}
    (hbounded : ∀ w, Bornology.IsBounded (C w))
    (hdiam : Integrable (fun w => Metric.diam (C w)) Q)
    (hx : MeasurableSet {w | x ∈ C w}) (hy : MeasurableSet {w | y ∈ C w})
    (hP : 1 - α ≤ P.real {w | x ∈ C w}) (hQ : 1 - α ≤ Q.real {w | y ∈ C w}) :
    dist x y * max (1 - 2 * α - tv P Q) 0 ≤ ∫ w, Metric.diam (C w) ∂Q := by
  let E := {w | x ∈ C w} ∩ {w | y ∈ C w}
  have hE : MeasurableSet E := hx.inter hy
  calc
    _ ≤ dist x y * Q.real E :=
      mul_le_mul_of_nonneg_left (coverage_intersection hx hy hP hQ) dist_nonneg
    _ = ∫ w, E.indicator (fun _ => dist x y) w ∂Q := by
      rw [integral_indicator_const _ hE, smul_eq_mul, mul_comm]
    _ ≤ _ := by
      refine integral_mono ((integrable_const _).indicator hE) hdiam ?_
      intro w
      by_cases hw : w ∈ E
      · rw [indicator_of_mem hw]
        exact Metric.dist_le_diam_of_mem (hbounded w) hw.1 hw.2
      · rw [indicator_of_not_mem hw]
        exact Metric.diam_nonneg

/-- The sum of the two errors dominates the target distance times the common mass. -/
theorem risk_sum (est : Ω → T) (x y : T)
    (hx : Integrable (fun w => dist (est w) x) P)
    (hy : Integrable (fun w => dist (est w) y) Q) :
    dist x y * (1 - tv P Q) ≤
      (∫ w, dist (est w) x ∂P) + (∫ w, dist (est w) y ∂Q) := by
  let R := P ⊓ Q
  have hP : R ≤ P := inf_le_left
  have hQ : R ≤ Q := inf_le_right
  haveI : IsFiniteMeasure R := isFiniteMeasure_of_le P hP
  calc
    _ ≤ dist x y * R.real univ :=
      mul_le_mul_of_nonneg_left (overlap_lower P Q) dist_nonneg
    _ = ∫ _ : Ω, dist x y ∂R := by rw [integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ w, dist (est w) x + dist (est w) y ∂R := by
      refine integral_mono (integrable_const _) ((hx.mono_measure hP).add (hy.mono_measure hQ)) ?_
      intro w
      exact dist_triangle_left x y (est w)
    _ ≤ _ := by
      rw [integral_add (hx.mono_measure hP) (hy.mono_measure hQ)]
      exact add_le_add
        (integral_mono_measure hP (ae_of_all _ fun _ => dist_nonneg) hx)
        (integral_mono_measure hQ (ae_of_all _ fun _ => dist_nonneg) hy)

/-- Corollary 'cor:pointminimax' before substituting the path and its TV bound. -/
theorem point_risk (est : Ω → T) (x y : T)
    (hx : Integrable (fun w => dist (est w) x) P)
    (hy : Integrable (fun w => dist (est w) y) Q) :
    dist x y * (1 - tv P Q) / 2 ≤
      max (∫ w, dist (est w) x ∂P) (∫ w, dist (est w) y ∂Q) := by
  have h := risk_sum est x y hx hy
  generalize (∫ w, dist (est w) x ∂P) = a at *
  generalize (∫ w, dist (est w) y ∂Q) = b at *
  linarith [le_max_left a b, le_max_right a b]


section Minimax

variable {Θ : Type*} [CompactSpace T]
variable (law : Θ → Measure Ω) (target : Θ → T)

private theorem bounded_loss {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {M : ℝ}
    (hf : Measurable f) (h0 : ∀ w, 0 ≤ f w) (hM : ∀ w, f w ≤ M) :
    Integrable f μ ∧ (∫ w, f w ∂μ) ≤ M := by
  have hi : Integrable f μ := by
    apply (integrable_const M).mono' hf.aestronglyMeasurable
    apply ae_of_all
    intro w
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 w)]
    exact hM w
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ _ : Ω, M ∂μ := integral_mono hi (integrable_const M) hM
    _ = M := by rw [integral_const, measureReal_univ_eq_one, one_smul]

/-- Membership events and the diameter suffice here. Any extra measurability requirement
on admissible regions preserves the lower bound. Use the restricted parameter class as Θ. -/
def Honest (α : ℝ) (C : Ω → Set T) : Prop :=
  (∀ t, MeasurableSet {w | t ∈ C w}) ∧ Measurable (fun w => Metric.diam (C w)) ∧
    ∀ θ, 1 - α ≤ (law θ).real {w | target θ ∈ C w}

def diameterMinimax (α : ℝ) : ℝ :=
  ⨅ C : {C : Ω → Set T // Honest law target α C},
    ⨆ θ, ∫ w, Metric.diam (C.val w) ∂law θ

variable [∀ θ, IsProbabilityMeasure (law θ)]

/-- A lower bound for the actual infimum of worst-case expected diameters on a class. -/
theorem diameter_minimax_lower (a b : Θ) {α : ℝ} (hα : 0 ≤ α) :
    dist (target a) (target b) * max (1 - 2 * α - tv (law a) (law b)) 0 ≤
      diameterMinimax law target α := by
  haveI : Nonempty {C : Ω → Set T // Honest law target α C} := by
    refine ⟨⟨fun _ => univ, ?_, measurable_const, ?_⟩⟩
    · intro t
      simp
    · intro θ
      simpa using hα
  unfold diameterMinimax
  apply le_ciInf
  rintro ⟨C, hC, hD, hcover⟩
  have hbound (θ : Θ) := bounded_loss (μ := law θ) hD (fun _ => Metric.diam_nonneg)
    (fun w => Metric.diam_mono (subset_univ (C w)) Metric.isBounded_of_compactSpace)
  refine le_ciSup_of_le ?_ b ?_
  · refine ⟨Metric.diam (univ : Set T), ?_⟩
    rintro _ ⟨θ, rfl⟩
    exact (hbound θ).2
  · exact confidence_diameter C (target a) (target b)
      (fun _ => Metric.isBounded_of_compactSpace) (hbound b).1 (hC _) (hC _)
      (hcover a) (hcover b)

variable [MeasurableSpace T] [BorelSpace T]

def pointMinimax : ℝ :=
  ⨅ est : {f : Ω → T // Measurable f},
    ⨆ θ, ∫ w, dist (est.val w) (target θ) ∂law θ

/-- The factor 1/4 in the paper follows by taking a pair with TV at most 1/2. -/
theorem point_minimax_lower (a b : Θ) :
    dist (target a) (target b) * (1 - tv (law a) (law b)) / 2 ≤
      pointMinimax law target := by
  haveI : Nonempty {f : Ω → T // Measurable f} := ⟨⟨fun _ => target a, measurable_const⟩⟩
  unfold pointMinimax
  apply le_ciInf
  rintro ⟨est, hest⟩
  have hbound (θ : Θ) := bounded_loss (μ := law θ)
    (f := fun w => dist (est w) (target θ))
    ((continuous_id.dist (continuous_const (y := target θ))).measurable.comp hest)
    (fun _ => dist_nonneg)
    (fun w => Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
      (mem_univ (est w)) (mem_univ (target θ)))
  have hupper : BddAbove (range fun θ => ∫ w, dist (est w) (target θ) ∂law θ) := by
    refine ⟨Metric.diam (univ : Set T), ?_⟩
    rintro _ ⟨θ, rfl⟩
    exact (hbound θ).2
  exact (point_risk est (target a) (target b) (hbound a).1 (hbound b).1).trans
    (max_le (le_ciSup hupper a) (le_ciSup hupper b))

end Minimax



section Information

/-- Integrating a bounded real feature against a submeasure changes its mean by at most
the missing mass. This formulation handles the common part of singular laws as well. -/
private theorem integral_submeasure {R : Measure Ω} [IsFiniteMeasure R] (hle : R ≤ P)
    {f : Ω → ℝ} (hf : Integrable f P) (h : ∀ w, |f w| ≤ 1) :
    |(∫ w, f w ∂P) - (∫ w, f w ∂R)| ≤ 1 - R.real univ := by
  have h₁ := integral_mono_measure hle
    (f := fun w => 1 - f w) (ae_of_all _ fun w => sub_nonneg.mpr (abs_le.mp (h w)).2)
    ((integrable_const _).sub hf)
  have h₂ := integral_mono_measure hle
    (f := fun w => f w + 1) (ae_of_all _ fun w => neg_le_iff_add_nonneg.mp (abs_le.mp (h w)).1)
    (hf.add (integrable_const _))
  rw [integral_sub (integrable_const _) (hf.mono_measure hle),
    integral_sub (integrable_const _) hf] at h₁
  rw [integral_add (hf.mono_measure hle) (integrable_const _),
    integral_add hf (integrable_const _)] at h₂
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_univ_eq_one] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Each bounded cosine coordinate is controlled by twice TV, as used in 'cor:sharpchi'. -/
theorem feature_le_twice_tv (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → ℝ) (hf : Measurable f) (h : ∀ w, |f w| ≤ 1) :
    |(∫ w, f w ∂P) - (∫ w, f w ∂Q)| ≤ 2 * tv P Q := by
  have hi (μ : Measure Ω) [IsProbabilityMeasure μ] : Integrable f μ := by
    refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ ?_)
    intro w
    rw [Real.norm_eq_abs]
    exact h w
  haveI : IsFiniteMeasure (P ⊓ Q) := isFiniteMeasure_of_le P inf_le_left
  have hp := abs_sub_le_iff.mp (integral_submeasure (R := P ⊓ Q) inf_le_left (hi P) h)
  have hq := abs_sub_le_iff.mp (integral_submeasure (R := P ⊓ Q) inf_le_right (hi Q) h)
  have ho := overlap_lower P Q
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Let f be the centered likelihood ratio dP/dQ - 1, specified by its integrals
over measurable events. Its second moment under Q is Pearson divergence.
For an event A and d = P(A) - Q(A), integrate the square of
f - 2d (2 1_A - 1) to obtain 4 d² ≤ E_Q[f²]. -/
theorem twice_tv_le_sqrt_pearson (f : Ω → ℝ)
    (hf : Integrable f Q) (hf₂ : Integrable (fun w => f w ^ 2) Q)
    (hlaw : ∀ A : Set Ω, MeasurableSet A → P.real A - Q.real A = ∫ w in A, f w ∂Q) :
    2 * tv P Q ≤ Real.sqrt (∫ w, f w ^ 2 ∂Q) := by
  have hzero := hlaw univ MeasurableSet.univ
  rw [measureReal_univ_eq_one, measureReal_univ_eq_one, sub_self, setIntegral_univ] at hzero
  suffices ht : tv P Q ≤ Real.sqrt (∫ w, f w ^ 2 ∂Q) / 2 by linarith
  unfold tv
  refine csSup_le ⟨_, univ, MeasurableSet.univ, rfl⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  let d := P.real A - Q.real A
  have hprob : (∫ w, A.indicator f w ∂Q) = d :=
    (integral_indicator hA).trans (hlaw A hA).symm
  have hsq : 0 ≤ ∫ w, (f w ^ 2 + 4 * d ^ 2) + (4 * d) * f w -
      (8 * d) * A.indicator f w ∂Q := by
    apply integral_nonneg
    intro w
    change 0 ≤ (f w ^ 2 + 4 * d ^ 2) + (4 * d) * f w - (8 * d) * A.indicator f w
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      nlinarith [sq_nonneg (f w - 2 * d)]
    · rw [indicator_of_not_mem hw]
      nlinarith [sq_nonneg (f w + 2 * d)]
  have hbase : Integrable (fun w => f w ^ 2 + 4 * d ^ 2) Q := hf₂.add (integrable_const _)
  have hsum : Integrable (fun w => f w ^ 2 + 4 * d ^ 2 + (4 * d) * f w) Q :=
    hbase.add (hf.const_mul _)
  rw [integral_sub hsum ((hf.indicator hA).const_mul (8 * d)),
    integral_add hbase (hf.const_mul _), integral_add hf₂ (integrable_const _),
    integral_const_mul (4 * d), integral_const_mul (8 * d), hprob, ← hzero, integral_const,
    measureReal_univ_eq_one, one_smul] at hsq
  change |d| ≤ _
  have hfinal : 2 * |d| ≤ Real.sqrt (∫ w, f w ^ 2 ∂Q) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, sq_abs]
    linarith
  linarith

end Information




section Products

/- The two helpers specialize the volume-based finite-product theorems to
arbitrary finite measures, allowing a different restriction in each coordinate. -/
theorem prod_integrable {N : ℕ} {X : Fin N → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : Fin N) → Measure (X i))
    [∀ i, IsFiniteMeasure (μ i)] (f : (i : Fin N) → X i → ℝ)
    (hi : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun w => ∏ i, f i (w i)) (Measure.pi μ) := by
  letI : ∀ i, MeasureSpace (X i) := fun i => ⟨μ i⟩
  haveI : ∀ i, SigmaFinite (volume : Measure (X i)) :=
    fun i => (inferInstance : SigmaFinite (μ i))
  exact Integrable.fin_nat_prod (E := X) (f := f) hi

private theorem prod_integral {N : ℕ} {X : Fin N → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : Fin N) → Measure (X i))
    [∀ i, IsFiniteMeasure (μ i)] (f : (i : Fin N) → X i → ℝ) :
    (∫ w, ∏ i, f i (w i) ∂Measure.pi μ) = ∏ i, ∫ w, f i w ∂(μ i) := by
  letI : ∀ i, MeasureSpace (X i) := fun i => ⟨μ i⟩
  haveI : ∀ i, SigmaFinite (volume : Measure (X i)) :=
    fun i => (inferInstance : SigmaFinite (μ i))
  exact integral_fin_nat_prod_eq_prod (E := X) f

/-- A likelihood ratio for a single observation gives the product likelihood ratio
on all measurable events, by uniqueness of finite products on measurable rectangles. -/
theorem product_likelihood (N : ℕ) (L : Ω → ℝ) (hL : ∀ w, 0 ≤ L w)
    (hi : Integrable L Q)
    (hlaw : ∀ A : Set Ω, MeasurableSet A → P.real A = ∫ w in A, L w ∂Q)
    (A : Set (Fin N → Ω)) (hA : MeasurableSet A) :
    (Measure.pi (fun _ : Fin N => P)).real A =
      ∫ w in A, ∏ i, L (w i) ∂Measure.pi (fun _ : Fin N => Q) := by
  let R := Measure.pi (fun _ : Fin N => Q)
  let F := fun w : Fin N → Ω => ∏ i, L (w i)
  have hF : ∀ w, 0 ≤ F w := fun _ => Finset.prod_nonneg fun _ _ => hL _
  have hI : Integrable F R :=
    prod_integrable (X := fun _ : Fin N => Ω) (fun _ => Q) (fun _ => L) (fun _ => hi)
  have aux (E : Set (Fin N → Ω)) (hE : MeasurableSet E) :
      (R.withDensity fun x => ENNReal.ofReal (F x)) E =
        ENNReal.ofReal (∫ x in E, F x ∂R) := by
    rw [withDensity_apply _ hE]
    exact (ofReal_integral_eq_lintegral_ofReal hI.integrableOn (ae_of_all _ hF)).symm
  have heq : Measure.pi (fun _ : Fin N => P) =
      R.withDensity (fun x => ENNReal.ofReal (F x)) := by
    apply Measure.pi_eq
    intro s hs
    rw [aux _ (MeasurableSet.univ_pi hs)]
    unfold R F
    rw [Measure.restrict_pi_pi,
      prod_integral (X := fun _ : Fin N => Ω) (fun i => Q.restrict (s i)) (fun _ => L),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun w => hL w))]
    apply Finset.prod_congr rfl
    intro i _
    rw [← hlaw (s i) (hs i), ofReal_measureReal]
  rw [measureReal_def, heq, aux _ hA, ENNReal.toReal_ofReal (integral_nonneg hF)]


theorem centered_second (L : Ω → ℝ) (hi : Integrable L Q)
    (hi₂ : Integrable (fun w => L w ^ 2) Q) (hone : (∫ w, L w ∂Q) = 1) :
    Integrable (fun w => (L w - 1) ^ 2) Q ∧
    (∫ w, (L w - 1) ^ 2 ∂Q) = (∫ w, L w ^ 2 ∂Q) - 1 := by
  have h : Integrable (fun w => L w ^ 2 - 2 * L w) Q :=
    hi₂.sub (hi.const_mul _)
  have heq (w : Ω) : (L w - 1) ^ 2 = L w ^ 2 - 2 * L w + 1 := by ring
  simp_rw [heq]
  refine ⟨h.add (integrable_const _), ?_⟩
  rw [integral_add h (integrable_const _), integral_sub hi₂ (hi.const_mul _),
    integral_const_mul, hone, integral_const, measureReal_univ_eq_one, one_smul]
  ring

/-- Exact tensorization of Pearson divergence for the product likelihood ratio. -/
theorem product_pearson (N : ℕ) (L : Ω → ℝ)
    (hi : Integrable L Q) (hi₂ : Integrable (fun w => L w ^ 2) Q)
    (hone : (∫ w, L w ∂Q) = 1) :
    (∫ w, ((∏ i, L (w i)) - 1) ^ 2 ∂Measure.pi (fun _ : Fin N => Q)) =
      (1 + ∫ w, (L w - 1) ^ 2 ∂Q) ^ N - 1 := by
  let R := Measure.pi (fun _ : Fin N => Q)
  let F := fun w : Fin N → Ω => ∏ i, L (w i)
  have hI : Integrable F R :=
    prod_integrable (X := fun _ : Fin N => Ω) (fun _ => Q) (fun _ => L) (fun _ => hi)
  have hI₂ : Integrable (fun w => F w ^ 2) R := by
    unfold F
    simp_rw [← Finset.prod_pow]
    exact prod_integrable (X := fun _ : Fin N => Ω) (fun _ => Q)
      (fun _ w => L w ^ 2) (fun _ => hi₂)
  have hmean : (∫ w, F w ∂R) = 1 := by
    unfold R F
    rw [prod_integral (X := fun _ : Fin N => Ω) (fun _ => Q) (fun _ => L)]
    simp [hone]
  have hsq : (∫ w, F w ^ 2 ∂R) = (∫ w, L w ^ 2 ∂Q) ^ N := by
    unfold R F
    simp_rw [← Finset.prod_pow]
    rw [prod_integral (X := fun _ : Fin N => Ω) (fun _ => Q) (fun _ w => L w ^ 2)]
    simp
  change (∫ w, (F w - 1) ^ 2 ∂R) = _
  rw [(centered_second F hI hI₂ hmean).2, hsq, (centered_second L hi hi₂ hone).2,
    add_sub_cancel]

/-- Elementary local bound for the tensorized divergence. -/
theorem product_growth (N : ℕ) {z : ℝ} (hz : 0 ≤ z) (hsmall : (N : ℝ) * z ≤ 1 / 2) :
    (1 + z) ^ N - 1 ≤ 2 * N * z := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hsmall ⊢
    have hprev : (n : ℝ) * z ≤ 1 / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_right (ih hprev) (show 0 ≤ 1 + z by linarith)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hprev hz]

/-- Local form of 'eq:producttv' by a direct Pearson argument. The smallness restriction
holds for the two-point lower bound after decreasing the path constant. -/
theorem product_tv (N : ℕ) (L : Ω → ℝ) (hL : ∀ w, 0 ≤ L w)
    (hi : Integrable L Q) (hi₂ : Integrable (fun w => L w ^ 2) Q)
    (hlaw : ∀ A : Set Ω, MeasurableSet A → P.real A = ∫ w in A, L w ∂Q)
    (hsmall : (N : ℝ) * (∫ w, (L w - 1) ^ 2 ∂Q) ≤ 1 / 2) :
    tv (Measure.pi (fun _ : Fin N => P)) (Measure.pi (fun _ : Fin N => Q)) ≤
      Real.sqrt ((N : ℝ) * (∫ w, (L w - 1) ^ 2 ∂Q) / 2) := by
  let R := Measure.pi (fun _ : Fin N => Q)
  let S := Measure.pi (fun _ : Fin N => P)
  let F := fun w : Fin N → Ω => ∏ i, L (w i)
  have hI : Integrable F R :=
    prod_integrable (X := fun _ : Fin N => Ω) (fun _ => Q) (fun _ => L) (fun _ => hi)
  have hI₂ : Integrable (fun w => F w ^ 2) R := by
    unfold F
    simp_rw [← Finset.prod_pow]
    exact prod_integrable (X := fun _ : Fin N => Ω) (fun _ => Q)
      (fun _ w => L w ^ 2) (fun _ => hi₂)
  have hprod (A : Set (Fin N → Ω)) (hA : MeasurableSet A) :
      S.real A = ∫ w in A, F w ∂R := product_likelihood N L hL hi hlaw A hA
  have hone := hlaw univ MeasurableSet.univ
  have hmean := hprod univ MeasurableSet.univ
  rw [measureReal_univ_eq_one, setIntegral_univ] at hone hmean
  have hchange (A : Set (Fin N → Ω)) (hA : MeasurableSet A) :
      S.real A - R.real A = ∫ w in A, F w - 1 ∂R := by
    rw [hprod A hA, integral_sub hI.integrableOn (integrable_const _),
      setIntegral_const, smul_eq_mul, mul_one]
  have ht := twice_tv_le_sqrt_pearson (fun w => F w - 1)
    (hI.sub (integrable_const _)) (centered_second F hI hI₂ hmean.symm).1 hchange
  have hfac : (∫ w, (F w - 1) ^ 2 ∂R) = (1 + ∫ w, (L w - 1) ^ 2 ∂Q) ^ N - 1 :=
    product_pearson N L hi hi₂ hone.symm
  have hg := product_growth N (integral_nonneg (fun _ => sq_nonneg _)) hsmall
  have hs : Real.sqrt (∫ w, (F w - 1) ^ 2 ∂R) ≤
      2 * Real.sqrt ((N : ℝ) * (∫ w, (L w - 1) ^ 2 ∂Q) / 2) := by
    nth_rw 1 [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [hfac]
    linarith
  change tv S R ≤ _
  linarith

end Products

end Calibration.Testing
