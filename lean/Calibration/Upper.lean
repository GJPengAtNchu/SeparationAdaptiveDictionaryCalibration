import Calibration.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Calibration.Rates
import Calibration.Testing
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Calibration upper bounds (Section 4)

The feature metric can be the sup metric on a finite family of real coordinates.
The region lives in the target space. All results are uniform in the choice of
true parameter. The inverse estimates are
hypotheses. The final theorems supply the scalar concentration inputs from
i.i.d. sampling and bounded cosine values, and apply to either bank.
-/

noncomputable section
open Set MeasureTheory

namespace Calibration.Upper

variable {Θ E Y Ω : Type*} [MetricSpace E] [MetricSpace Y] [MeasurableSpace Ω]

/-- The feasible parameter set projected to the calibration target. -/
def region (b : Θ → E) (T : Θ → Y) (h : ℝ) (z : E) : Set Y :=
  T '' {θ | dist (b θ) z ≤ h}

omit [MetricSpace Y] in
theorem covers_of_close {b : Θ → E} {T : Θ → Y} {h : ℝ} {z : E} {θ : Θ}
    (hz : dist (b θ) z ≤ h) : T θ ∈ region b T h z :=
  ⟨θ, hz, rfl⟩

/-- Global deterministic diameter, including the empty region. -/
theorem diameter_global {b : Θ → E} {T : Θ → Y} {C q h : ℝ}
    (hbound : Bornology.IsBounded (range T)) (hC : 0 ≤ C) (hq : 0 ≤ q) (hh : 0 ≤ h)
    (hinv : ∀ θ θ', dist (T θ) (T θ') ≤ C * dist (b θ) (b θ') ^ q) (z : E) :
    Metric.diam (region b T h z) ≤ min (Metric.diam (range T)) (C * (2*h) ^ q) := by
  refine le_min (Metric.diam_mono (image_subset_range _ _) hbound) ?_
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg hC (Real.rpow_nonneg (by positivity) _)) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change dist (b x) z ≤ h at hx
  change dist (b y) z ≤ h at hy
  apply (hinv x y).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow dist_nonneg _ hq
  linarith [dist_triangle_right (b x) (b y) z]

/-- A one-sided modulus at the truth suffices, even on a sample that excludes it. -/
theorem diameter_one_sided {b : Θ → E} {T : Θ → Y} {θ : Θ} {h : ℝ}
    {w : ℝ → ℝ} (hw : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → w a ≤ w b) (hw0 : ∀ r, 0 ≤ r → 0 ≤ w r) (hh : 0 ≤ h)
    (hinv : ∀ θ', dist (T θ) (T θ') ≤ w (dist (b θ) (b θ'))) (z : E) :
    Metric.diam (region b T h z) ≤ 2 * w (h + dist (b θ) z) := by
  have hub : ∀ y ∈ region b T h z, dist (T θ) y ≤ w (h + dist (b θ) z) := by
    rintro _ ⟨x, hx, rfl⟩
    change dist (b x) z ≤ h at hx
    exact (hinv x).trans (hw dist_nonneg (by linarith [dist_triangle_right (b θ) (b x) z]))
  refine Metric.diam_le_of_forall_dist_le
    (mul_nonneg (by norm_num) (hw0 _ (add_nonneg hh dist_nonneg))) ?_
  intro x hx y hy
  linarith [dist_triangle_left x y (T θ), hub x hx, hub y hy]

/-- Existence of a finite feature net with representatives in the parameter space. -/
theorem finite_net {b : Θ → E} (hb : IsCompact (range b)) {r : ℝ} (hr : 0 < r) :
    ∃ s : Set Θ, s.Finite ∧ ∀ θ, ∃ u ∈ s, dist (b θ) (b u) ≤ r := by
  obtain ⟨s, hsub, hs, hcov⟩ := finite_cover_balls_of_compact hb hr
  choose rep hrep using (fun x : s => show ∃ θ, b θ = x.val from hsub x.property)
  letI := hs.fintype
  refine ⟨range rep, finite_range rep, fun θ => ?_⟩
  obtain ⟨x, hxs, hx⟩ := Set.mem_iUnion₂.mp (hcov (mem_range_self θ))
  refine ⟨rep ⟨x, hxs⟩, mem_range_self _, ?_⟩
  rw [hrep]
  exact (Metric.mem_ball.mp hx).le

/-- The deterministic error for a minimum-discrepancy fit on a fixed net. -/
theorem fit_error {b : Θ → E} {θ fit : Θ} {s : Set Θ} {r : ℝ} {z : E}
    (hnet : ∃ u ∈ s, dist (b θ) (b u) ≤ r)
    (hopt : ∀ u ∈ s, dist (b fit) z ≤ dist (b u) z) :
    dist (b θ) (b fit) ≤ 2 * dist (b θ) z + r := by
  obtain ⟨u, hu, hr⟩ := hnet
  linarith [hopt u hu, dist_triangle_left (b u) z (b θ), dist_triangle_right (b θ) (b fit) z]

section Measurability

variable [TopologicalSpace Θ] [CompactSpace Θ] {b : Θ → E} {T : Θ → Y}

/-- The projection of the closed joint incidence set remains closed since Θ is compact. -/
theorem closed_hit (hb : Continuous b) (hT : Continuous T) (h : ℝ)
    {F : Set Y} (hF : IsClosed F) :
    IsClosed {z | (region b T h z ∩ F).Nonempty} := by
  let S : Set (E × Θ) := {p | dist (b p.2) p.1 ≤ h} ∩ {p | T p.2 ∈ F}
  have hc : IsClosed S := (isClosed_le ((hb.comp continuous_snd).dist continuous_fst)
      continuous_const).inter (hF.preimage (hT.comp continuous_snd))
  have he : {z | (region b T h z ∩ F).Nonempty} = Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨_, ⟨θ, hθ, rfl⟩, ht⟩
      exact ⟨(z, θ), ⟨hθ, ht⟩, rfl⟩
    · rintro ⟨⟨z, θ⟩, ⟨hθ, ht⟩, rfl⟩
      exact ⟨T θ, ⟨θ, hθ, rfl⟩, ht⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

theorem closed_membership (hb : Continuous b) (hT : Continuous T) (h : ℝ) (t : Y) :
    IsClosed {z | t ∈ region b T h z} := by
  simpa using closed_hit hb hT h (isClosed_singleton (x := t))

theorem compact_region (hb : Continuous b) (hT : Continuous T) (h : ℝ) (z : E) :
    IsCompact (region b T h z) :=
  (isClosed_le (hb.dist continuous_const) continuous_const).isCompact.image hT

/-- Strictly positive diameter levels are attained by two feasible parameters. -/
theorem closed_diameter_level (hb : Continuous b) (hT : Continuous T) (h : ℝ)
    {r : ℝ} (hr : 0 < r) :
    IsClosed {z | r ≤ Metric.diam (region b T h z)} := by
  let S : Set (E × Θ × Θ) :=
    ({p | dist (b p.2.1) p.1 ≤ h} ∩ {p | dist (b p.2.2) p.1 ≤ h}) ∩
      {p | r ≤ dist (T p.2.1) (T p.2.2)}
  have hc : IsClosed S := by
    refine IsClosed.inter (IsClosed.inter (isClosed_le ?_ continuous_const)
      (isClosed_le ?_ continuous_const)) (isClosed_le continuous_const ?_)
    · exact (hb.comp continuous_snd.fst).dist continuous_fst
    · exact (hb.comp continuous_snd.snd).dist continuous_fst
    · exact (hT.comp continuous_snd.fst).dist (hT.comp continuous_snd.snd)
  have he : {z | r ≤ Metric.diam (region b T h z)} = Prod.fst '' S := by
    ext z
    let A := region b T h z
    have hA := compact_region hb hT h z
    constructor
    · intro hz
      change r ≤ Metric.diam A at hz
      have hn : A.Nonempty := by
        by_contra hem
        rw [Set.not_nonempty_iff_eq_empty.mp hem, Metric.diam_empty] at hz
        exact not_le.mpr hr hz
      obtain ⟨⟨u,v⟩, ⟨hu,hv⟩, hmax⟩ := (hA.prod hA).exists_isMaxOn (hn.prod hn)
        (continuous_fst.dist continuous_snd).continuousOn
      have hu' : u ∈ A := hu
      have hv' : v ∈ A := hv
      have hd : Metric.diam A ≤ dist u v :=
        Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy =>
          hmax (show (x,y) ∈ A ×ˢ A from ⟨hx,hy⟩)
      obtain ⟨x, hx, rfl⟩ := hu'
      obtain ⟨y, hy, rfl⟩ := hv'
      exact ⟨(z,x,y), ⟨⟨hx,hy⟩, hz.trans hd⟩, rfl⟩
    · rintro ⟨⟨z,x,y⟩, ⟨⟨hx,hy⟩, hxy⟩, rfl⟩
      exact le_trans (show r ≤ dist (T x) (T y) from hxy)
        (Metric.dist_le_diam_of_mem hA.isBounded ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩)
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

theorem measurable_diameter [MeasurableSpace E] [BorelSpace E]
    (hb : Continuous b) (hT : Continuous T) (h : ℝ) :
    Measurable (fun z => Metric.diam (region b T h z)) := by
  apply measurable_of_Ici
  intro r
  rcases le_or_gt r 0 with hr | hr
  · have he : (fun z => Metric.diam (region b T h z)) ⁻¹' Ici r = univ :=
      Set.eq_univ_of_forall fun _ => hr.trans Metric.diam_nonneg
    rw [he]
    exact MeasurableSet.univ
  · exact (closed_diameter_level hb hT h hr).measurableSet

end Measurability

theorem measurable_hit [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace E] [BorelSpace E] {b : Θ → E} {T : Θ → Y}
    (hb : Continuous b) (hT : Continuous T) (h : ℝ) {U : Set Y} (hU : IsOpen U) :
    MeasurableSet {z | (region b T h z ∩ U).Nonempty} := by
  obtain ⟨F,hF,_,he,_⟩ := hU.exists_iUnion_isClosed
  have hu : {z | (region b T h z ∩ U).Nonempty} =
      ⋃ n, {z | (region b T h z ∩ F n).Nonempty} := by
    ext z
    rw [← he]
    simp only [mem_setOf_eq, mem_iUnion, Set.Nonempty, mem_inter_iff]
    exact ⟨fun ⟨y,hy,n,hn⟩ => ⟨n,y,hy,hn⟩, fun ⟨n,y,hy,hn⟩ => ⟨y,hy,n,hn⟩⟩
  rw [hu]
  exact MeasurableSet.iUnion fun n => (closed_hit hb hT h (hF n)).measurableSet

/-- A finite ordered list admits a measurable first-minimizer rule.
The construction chooses the head whenever its score ties the best tail score. -/
theorem measurable_fit [MeasurableSpace Θ] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {b : Θ → E} (hb : Measurable b)
    (s : List Θ) (hs : s ≠ []) :
    ∃ pick : E → Θ, Measurable pick ∧ ∀ z, pick z ∈ s ∧
      ∀ u ∈ s, dist (b (pick z)) z ≤ dist (b u) z := by
  induction s with
  | nil => exact (hs rfl).elim
  | cons a s ih =>
    classical
    by_cases hnil : s = []
    · subst s
      exact ⟨fun _ => a, measurable_const, by simp⟩
    obtain ⟨g, hg, hbest⟩ := ih hnil
    let A := {z : E | dist (b a) z ≤ dist (b (g z)) z}
    have hm : MeasurableSet A := measurableSet_le (measurable_const.dist measurable_id)
      ((hb.comp hg).dist measurable_id)
    refine ⟨A.piecewise (fun _ => a) g, Measurable.piecewise hm measurable_const hg, fun z => ?_⟩
    rcases hbest z with ⟨hgs,hmin⟩
    by_cases hz : z ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hz]
      refine ⟨List.mem_cons_self, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact le_rfl
      · exact (show dist (b a) z ≤ dist (b (g z)) z from hz).trans (hmin u hu)
    · rw [Set.piecewise_eq_of_not_mem _ _ _ hz]
      refine ⟨List.mem_cons_of_mem _ hgs, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact le_of_not_ge hz
      · exact hmin u hu

section Concentration

open ProbabilityTheory

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {N : ℕ} {J : Type*} [Fintype J]

omit [IsProbabilityMeasure μ] in
/-- The scalar sub-Gaussian premise is invariant under reflection. -/
theorem subgaussian_reflect {X : Ω → ℝ} (hx : HasSubgaussianMGF X 1 μ) :
    HasSubgaussianMGF (fun ω => -X ω) 1 μ where
  integrable_exp_mul t := by simpa only [neg_mul, mul_neg] using hx.integrable_exp_mul (-t)
  mgf_le t := by simpa only [mgf, neg_mul, mul_neg, neg_sq] using hx.mgf_le (-t)

/-- Hoeffding for a signed empirical average, with a scalar sub-Gaussian input. -/
theorem coordinate_tail {X : Fin N → Ω → ℝ} (hN : 0 < (N : ℝ))
    (hind : iIndepFun X μ) (hmgf : ∀ i, HasSubgaussianMGF (X i) 1 μ)
    {h : ℝ} (hh : 0 ≤ h) :
    μ.real {ω | h < |(∑ i, X i ω) / (N : ℝ)|} ≤
      2 * Real.exp (-(N : ℝ)*h^2/2) := by
  have single : ∀ W : Fin N → Ω → ℝ, iIndepFun W μ →
      (∀ i, HasSubgaussianMGF (W i) 1 μ) →
      μ.real {ω | h*N ≤ ∑ i, W i ω} ≤ Real.exp (-(N : ℝ)*h^2/2) := by
    intro W hw hs
    have hle := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hw
      (s := Finset.univ) (c := fun _ => 1) (fun i _ => hs i) (mul_nonneg hh hN.le)
    have hid : -(h * (N : ℝ)) ^ 2 / (2 * (N : ℝ)) = -(N : ℝ)*h^2/2 := by
      field_simp
      ring
    simpa [hid] using hle
  let W := fun (i : Fin N) (ω : Ω) => -X i ω
  have hw : iIndepFun W μ := hind.comp (fun _ (t : ℝ) => -t) (fun _ => measurable_id.neg)
  have hsub : {ω | h < |(∑ i, X i ω) / (N : ℝ)|} ⊆
      {ω | h*N ≤ ∑ i, X i ω} ∪ {ω | h*N ≤ ∑ i, W i ω} := by
    intro ω hω
    change h < |(∑ i, X i ω) / (N : ℝ)| at hω
    rw [abs_div, abs_of_pos hN, lt_div_iff₀ hN, lt_abs] at hω
    rcases hω with hright | hleft
    · exact Or.inl hright.le
    · right
      change h*N ≤ ∑ i, -(X i ω)
      rw [Finset.sum_neg_distrib]
      linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (single X hind hmgf) (single W hw (fun i => subgaussian_reflect (hmgf i)))

/-- No independence across frequencies is used in this union bound. -/
theorem bank_tail {z : Ω → J → ℝ} {v : J → ℝ} {h A : ℝ}
    (hh : 0 ≤ h) (hcoordinate : ∀ j, μ.real {ω | h < |v j - z ω j|} ≤ A) :
    μ.real {ω | h < dist v (z ω)} ≤ Fintype.card J * A := by
  let bad := fun j => {ω | h < |v j - z ω j|}
  have hs : {ω | h < dist v (z ω)} ⊆ ⋃ j, bad j := by
    intro ω hω
    by_contra hx
    apply not_le.mpr (show h < dist v (z ω) from hω)
    refine (dist_pi_le_iff hh).mpr fun j => ?_
    rw [Real.dist_eq]
    exact le_of_not_gt fun hj => hx (Set.mem_iUnion.mpr ⟨j,hj⟩)
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le bad).trans ?_)
  calc
    _ ≤ ∑ _ : J, A := Finset.sum_le_sum (fun j _ => hcoordinate j)
    _ = _ := by simp

def radius (J N : ℕ) (α : ℝ) : ℝ := Real.sqrt (2 * Real.log (2 * J / α) / N)

theorem radius_identity {j : ℕ} {α : ℝ} (hj : 1 ≤ (j : ℝ)) (hN : 0 < (N : ℝ))
    (ha : 0 < α) (ha' : α < 1) :
    (j : ℝ) * (2 * Real.exp (-(N : ℝ) * (radius j N α)^2 / 2)) = α := by
  have hp : 0 < (j : ℝ) := by linarith
  have hlog : 0 ≤ Real.log (2 * (j : ℝ) / α) := Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
  have hid : -(N : ℝ) * (radius j N α)^2 / 2 = -Real.log (2 * (j : ℝ) / α) := by
    unfold radius
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [hid, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp
  ring

omit [MetricSpace Y] in
/-- The region is honest at the stated logarithmic radius under independent centered
sub-Gaussian coordinate observations. The statement is pointwise in the arbitrary truth. -/
theorem honest [Nonempty J] {b : Θ → J → ℝ} {T : Θ → Y} {θ : Θ}
    {z : Ω → J → ℝ} {α : ℝ} (hN : 0 < (N : ℝ)) (ha : 0 < α) (ha' : α < 1)
    (hz : Measurable z) (X : J → Fin N → Ω → ℝ)
    (he : ∀ ω j, b θ j - z ω j = (∑ i, X j i ω) / (N : ℝ))
    (hind : ∀ j, iIndepFun (X j) μ) (hmgf : ∀ j i, HasSubgaussianMGF (X j i) 1 μ) :
    1 - α ≤ μ.real {ω | T θ ∈ region b T (radius (Fintype.card J) N α) (z ω)} := by
  let h := radius (Fintype.card J) N α
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hc : ∀ j, μ.real {ω | h < |b θ j - z ω j|} ≤ 2 * Real.exp (-(N : ℝ)*h^2/2) := by
    intro j
    simp_rw [he]
    exact coordinate_tail hN (hind j) (hmgf j) hh
  have ht := bank_tail hh hc
  have hj : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast (Fintype.card_pos (α := J))
  rw [show (Fintype.card J : ℝ) * (2 * Real.exp (-(N : ℝ)*h^2/2)) = α from
    radius_identity hj hN ha ha'] at ht
  have hm : MeasurableSet {ω | dist (b θ) (z ω) ≤ h} :=
    measurableSet_le (measurable_const.dist hz) measurable_const
  have heq : {ω | h < dist (b θ) (z ω)} = {ω | dist (b θ) (z ω) ≤ h}ᶜ := by
    ext ω
    simp
  rw [heq, measureReal_compl hm, measureReal_univ_eq_one] at ht
  refine le_trans (show 1 - α ≤ μ.real {ω | dist (b θ) (z ω) ≤ h} by linarith)
    (measureReal_mono ?_)
  exact fun _ hω => covers_of_close hω


/-- The optimized finite-family sub-Gaussian constant in Section 4. -/
def meanConstant (j : ℕ) : ℝ := Real.sqrt (2 * Real.log (2 * (j : ℝ)))

/-- The tangent bound at b controls the absolute maximum by a sum of two
exponentials per row. This does not require independence across rows. -/
private theorem tangent_pair (x b : ℝ) :
    |x| + 1 ≤ (Real.exp x + Real.exp (-x)) * Real.exp (-b) + b := by
  rw [add_mul, ← Real.exp_add, ← Real.exp_add]
  rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos hx]
    linarith [Real.add_one_le_exp (-x + -b), Real.exp_pos (x + -b)]
  · rw [abs_of_nonneg hx]
    linarith [Real.add_one_le_exp (x + -b), Real.exp_pos (-x + -b)]

set_option maxHeartbeats 900000 in
/-- Bound the expected sup norm by √(2 log(2J)/N). At t = √(2 log(2J)/N),
the sum of the 2J exponentials normalized by exp(N t²) has mean at most one. -/
theorem mean_error [Nonempty J] {v : J → ℝ} {z : Ω → J → ℝ}
    (hN : 0 < (N : ℝ)) (hz : Measurable z) (X : J → Fin N → Ω → ℝ)
    (he : ∀ ω j, v j - z ω j = (∑ i, X j i ω) / (N : ℝ))
    (hind : ∀ j, iIndepFun (X j) μ) (hmgf : ∀ j i, HasSubgaussianMGF (X j i) 1 μ) :
    Integrable (fun ω => dist v (z ω)) μ ∧
    (∫ ω, dist v (z ω) ∂μ) ≤ meanConstant (Fintype.card J) * (Real.sqrt N)⁻¹ := by
  let j := (Fintype.card J : ℝ)
  have hj : 1 ≤ j := by unfold j; exact_mod_cast (Fintype.card_pos (α := J))
  have hj' : 0 < j := by linarith
  let b := 2 * Real.log (2 * j)
  have hb : 0 < b := mul_pos (by norm_num) (Real.log_pos (by linarith))
  let t := Real.sqrt b * (Real.sqrt N)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht2 : (N : ℝ)*t^2 = b := by
    unfold t
    rw [mul_pow, inv_pow, Real.sq_sqrt hb.le, Real.sq_sqrt hN.le]
    field_simp
  let S := fun i ω => ∑ r, X i r ω
  have hS (i : J) : HasSubgaussianMGF (S i) N μ := by
    simpa [S] using HasSubgaussianMGF.sum_of_iIndepFun (hind i)
      (s := Finset.univ) (c := fun _ => 1) (fun r _ => hmgf i r)
  let f := fun i ω => (Real.exp (t * S i ω) + Real.exp (-t * S i ω)) * Real.exp (-b)
  have hf (i : J) : Integrable (f i) μ :=
    (((hS i).integrable_exp_mul t).add ((hS i).integrable_exp_mul (-t))).mul_const _
  have hmean (i : J) : (∫ ω, f i ω ∂μ) ≤ j⁻¹ := by
    dsimp only [f]
    rw [integral_mul_const, integral_add ((hS i).integrable_exp_mul t)
      ((hS i).integrable_exp_mul (-t))]
    have hm : (∫ ω, Real.exp (t * S i ω) ∂μ) + (∫ ω, Real.exp (-t * S i ω) ∂μ) ≤
        2 * Real.exp (b/2) := by
      rw [two_mul]
      simpa [mgf, ht2] using add_le_add ((hS i).mgf_le t) ((hS i).mgf_le (-t))
    refine (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, show b/2 + -b = -Real.log (2*j) by unfold b; ring,
      Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  let g := fun ω => (∑ i, f i ω) + b - 1
  have hg : Integrable g μ :=
    ((integrable_finset_sum Finset.univ (fun i _ => hf i)).add (integrable_const b)).sub
      (integrable_const 1)
  have hnt := mul_pos hN ht
  have hdom (ω : Ω) : dist v (z ω) ≤ g ω / (N*t) := by
    have each (i : J) : |t * S i ω| ≤ g ω := by
      have h := tangent_pair (t * S i ω) b
      rw [← neg_mul] at h
      have hsum : f i ω ≤ ∑ r, f r ω :=
        Finset.single_le_sum (f := fun r => f r ω) (fun r _ => by unfold f; positivity)
          (Finset.mem_univ i)
      change |t * S i ω| + 1 ≤ f i ω + b at h
      unfold g
      linarith
    have hg0 : 0 ≤ g ω := (abs_nonneg _).trans (each (Classical.arbitrary J))
    apply (dist_pi_le_iff (div_nonneg hg0 hnt.le)).mpr
    intro i
    rw [Real.dist_eq, he, abs_div, abs_of_pos hN, le_div_iff₀ hnt,
      ← mul_assoc, div_mul_cancel₀ _ hN.ne', mul_comm]
    simpa only [abs_mul, abs_of_pos ht, S] using each i
  have hd : Integrable (fun ω => dist v (z ω)) μ := by
    apply (hg.div_const _).mono' (measurable_const.dist hz).aestronglyMeasurable
    exact ae_of_all μ fun ω => by simpa only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hdom ω
  refine ⟨hd,(integral_mono hd (hg.div_const _) hdom).trans ?_⟩
  rw [integral_div, div_le_iff₀ hnt]
  change (∫ ω, g ω ∂μ) ≤ t * (N*t)
  rw [show t * (N*t) = b by rw [← ht2]; ring]
  have hs := integrable_finset_sum Finset.univ (fun i _ => hf i)
  unfold g
  have hsb : Integrable (fun ω => (∑ i, f i ω) + b) μ := hs.add (integrable_const b)
  rw [integral_sub hsb (integrable_const (1 : ℝ)),
    integral_add hs (integrable_const b), integral_finset_sum _ (fun i _ => hf i),
    integral_const, integral_const, measureReal_univ_eq_one, one_smul, one_smul]
  have hsum : (∑ i, ∫ ω, f i ω ∂μ) ≤ 1 :=
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmean i)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hj'.ne')
  linarith

end Concentration

/-- Jensen transfers an integrable feature discrepancy to a nonnegative loss,
for any Hölder exponent in [0,1]. -/
theorem expected_holder {μ : Measure Ω} [IsProbabilityMeasure μ] {d L : Ω → ℝ} {q C : ℝ}
    (hd : Integrable d μ) (hd0 : ∀ ω, 0 ≤ d ω) (hL : Measurable L) (hL0 : ∀ ω, 0 ≤ L ω)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (h : ∀ ω, L ω ≤ C * (d ω)^q) (hC : 0 ≤ C) :
    (∫ ω, L ω ∂μ) ≤ C * (∫ ω, d ω ∂μ)^q := by
  have hi : Integrable (fun ω => (d ω)^q) μ := by
    refine ((integrable_const (1 : ℝ)).add hd).mono'
      ((Real.continuous_rpow_const hq).comp_aestronglyMeasurable hd.aestronglyMeasurable) ?_
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hd0 ω) _)]
    change d ω ^ q ≤ 1 + d ω
    rcases le_total (d ω) 1 with ht | ht
    · linarith [Real.rpow_le_one (hd0 ω) ht hq, hd0 ω]
    · linarith [Real.rpow_le_self_of_one_le ht hq']
  have hLi : Integrable L μ := by
    refine (hi.const_mul C).mono' hL.aestronglyMeasurable (ae_of_all μ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hL0 ω)]
    exact h ω
  apply (integral_mono hLi (hi.const_mul C) h).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((Real.concaveOn_rpow hq hq').le_map_integral
    (Real.continuous_rpow_const hq).continuousOn isClosed_Ici (ae_of_all μ hd0) hd hi) hC


open Rates Testing ProbabilityTheory

/-- Once the mean feature discrepancy is at most K/√N, the global and local
inverse inequalities imply the rate of Theorem 2, including zero separation. -/
theorem expected_rate {μ : Measure Ω} [IsProbabilityMeasure μ] {d L : Ω → ℝ}
    {N C K Δ : ℝ} {m : ℕ} (hm : 0 < m) (hn : 0 < N) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hd : Integrable d μ) (hd0 : ∀ ω, 0 ≤ d ω)
    (hmean : (∫ ω, d ω ∂μ) ≤ K * noise N)
    (hL : Measurable L) (hL0 : ∀ ω, 0 ≤ L ω)
    (hglobal : ∀ ω, L ω ≤ C * (d ω)^(1/(m : ℝ)))
    (hsep : 0 < Δ → ∀ ω, L ω ≤ (C / Δ^(m-1)) * d ω) :
    (∫ ω, L ω ∂μ) ≤ C * K * rate m N Δ := by
  have hq : 0 ≤ 1 / (m : ℝ) := by positivity
  have hq' : 1 / (m : ℝ) ≤ 1 := (div_le_one (by positivity : 0 < (m : ℝ))).2
    (by exact_mod_cast (show 1 ≤ m from hm))
  rcases le_total Δ (edge m N) with he | he
  · rw [rate_collision hm hn he, mul_assoc]
    apply (expected_holder hd hd0 hL hL0 hq hq' hglobal hC).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply (Real.rpow_le_rpow (integral_nonneg hd0) hmean hq).trans
    rw [Real.mul_rpow (by linarith) (noise_pos hn).le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hK hq') (edge_pos m hn).le
  · have hp := (edge_pos m hn).trans_le he
    have hc : 0 ≤ C / Δ^(m-1) := by positivity
    have hlin : ∀ ω, L ω ≤ (C / Δ^(m-1)) * d ω ^ (1 : ℝ) := by simpa using hsep hp
    apply (expected_holder hd hd0 hL hL0 zero_le_one le_rfl hlin hc).trans
    rw [Real.rpow_one, rate_separated m he]
    exact (mul_le_mul_of_nonneg_left hmean hc).trans_eq (by ring)

/-- Both inverse branches. Gap information enters only on the first argument. -/
structure Inverse (b : Θ → E) (T : Θ → Y) (gap : Θ → ℝ) (m : ℕ) (C : ℝ) : Prop where
  holder : ∀ θ u, dist (T θ) (T u) ≤ C * dist (b θ) (b u) ^ (1 / (m : ℝ))
  linear : ∀ θ, 0 < gap θ → ∀ u,
    dist (T θ) (T u) ≤ (C / gap θ ^ (m-1)) * dist (b θ) (b u)

section Applications

variable {m N : ℕ} {J : Type*} [Fintype J] {C α : ℝ} {μ : Measure Ω}
variable [IsProbabilityMeasure μ] {z : Ω → J → ℝ}
variable {b : Θ → J → ℝ} {T : Θ → Y} {gap : Θ → ℝ}

/-- The mean-error argument applies at each truth and uses no estimate of the gap. -/
theorem point_upper {θ : Θ} {pick : (J → ℝ) → Θ} {s : Set Θ}
    (hm : 0 < m) (hn : 0 < (N : ℝ)) (hC : 0 ≤ C) (hi : Inverse b T gap m C)
    (hnet : ∃ u ∈ s, dist (b θ) (b u) ≤ noise N)
    (hopt : ∀ w u, u ∈ s → dist (b (pick w)) w ≤ dist (b u) w)
    (hL : Measurable (fun ω => dist (T (pick (z ω))) (T θ)))
    (hd : Integrable (fun ω => dist (b θ) (z ω)) μ)
    (hmean : (∫ ω, dist (b θ) (z ω) ∂μ) ≤ meanConstant (Fintype.card J) * noise N) :
    (∫ ω, dist (T (pick (z ω))) (T θ) ∂μ) ≤
      C * (2 * meanConstant (Fintype.card J) + 1) * rate m N (gap θ) := by
  have hk : 0 ≤ meanConstant (Fintype.card J) := by unfold meanConstant; positivity
  have hd' : Integrable (fun ω => 2 * dist (b θ) (z ω) + noise N) μ :=
    (hd.const_mul 2).add (integrable_const _)
  apply expected_rate hm hn hC (by linarith) hd' (fun ω =>
      add_nonneg (mul_nonneg (by norm_num) dist_nonneg) (noise_pos hn).le) _ hL (fun _ => dist_nonneg)
  · intro ω
    rw [dist_comm]
    exact (hi.holder θ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (fit_error hnet (hopt _)) (by positivity)) hC)
  · intro hp ω
    rw [dist_comm]
    exact (hi.linear θ hp _).trans (mul_le_mul_of_nonneg_left
      (fit_error hnet (hopt _)) (by positivity))
  · rw [integral_add (hd.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
        measureReal_univ_eq_one, one_smul]
    linarith

def radiusConstant (j : ℕ) (α : ℝ) := Real.sqrt (2 * Real.log (2*j/α))

theorem confidence_upper {θ : Θ}
    (hm : 0 < m) (hn : 0 < (N : ℝ)) (hC : 0 ≤ C) (hi : Inverse b T gap m C)
    (hL : Measurable (fun ω => Metric.diam (region b T (radius (Fintype.card J) N α) (z ω))))
    (hd : Integrable (fun ω => dist (b θ) (z ω)) μ)
    (hmean : (∫ ω, dist (b θ) (z ω) ∂μ) ≤ meanConstant (Fintype.card J) * noise N) :
    (∫ ω, Metric.diam (region b T (radius (Fintype.card J) N α) (z ω)) ∂μ) ≤
      (2 * C) * (1 + radiusConstant (Fintype.card J) α + meanConstant (Fintype.card J)) *
        rate m N (gap θ) := by
  let j := Fintype.card J
  let h := radius j N α
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hk : 0 ≤ meanConstant (Fintype.card J) := by unfold meanConstant; positivity
  have hr : 0 ≤ radiusConstant (Fintype.card J) α := Real.sqrt_nonneg _
  have hd' : Integrable (fun ω => h + dist (b θ) (z ω)) μ :=
    (integrable_const _).add hd
  apply expected_rate hm hn (mul_nonneg (by norm_num) hC) (by linarith) hd'
    (fun ω => add_nonneg hh dist_nonneg) _ hL (fun _ => Metric.diam_nonneg)
  · intro ω
    rw [mul_assoc]
    apply diameter_one_sided (θ := θ) (w := fun r => C * r^(1/(m : ℝ))) _ _ hh (hi.holder θ)
    · intro x y hx hxy
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hx hxy (by positivity)) hC
    · exact fun _ hx => mul_nonneg hC (Real.rpow_nonneg hx _)
  · intro hp ω
    rw [mul_div_assoc, mul_assoc]
    apply diameter_one_sided (θ := θ) (w := fun r => (C / gap θ ^ (m-1)) * r) _ _ hh
      (hi.linear θ hp)
    · exact fun _ _ _ hxy => mul_le_mul_of_nonneg_left hxy (by positivity)
    · exact fun _ hx => mul_nonneg (by positivity) hx
  · have hid : h = radiusConstant (Fintype.card J) α * noise N := by
      unfold h j radius radiusConstant noise
      rw [Real.sqrt_div' _ hn.le, div_eq_mul_inv]
    rw [integral_add (integrable_const _) hd, integral_const, measureReal_univ_eq_one, one_smul,
        hid]
    linarith [noise_pos hn]


variable {law : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (law θ)] [Nonempty J]
variable [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [MeasurableSpace Y] [BorelSpace Y]

/-- The input is the centered observation array at each truth.
There is no independence assumption between two coordinates of the same observation. -/
structure Sample (law : Θ → Measure Ω) (b : Θ → J → ℝ) (z : Ω → J → ℝ)
    (N : ℕ) (X : Θ → J → Fin N → Ω → ℝ) : Prop where
  observed : Measurable z
  average : ∀ θ ω j, b θ j - z ω j = (∑ i, X θ j i ω) / (N : ℝ)
  independent : ∀ θ j, iIndepFun (X θ j) (law θ)
  subgaussian : ∀ θ j i, HasSubgaussianMGF (X θ j i) 1 (law θ)

def pointConstant (j : ℕ) (C : ℝ) := C * (2 * meanConstant j + 1)
def diameterConstant (j : ℕ) (C α : ℝ) := (2*C) * (1 + radiusConstant j α + meanConstant j)

variable {X : Θ → J → Fin N → Ω → ℝ}

/-- One feature-based procedure for every truth simultaneously. Its construction
contains no separation threshold. The region also has measurable open hits by
`measurable_hit`. -/
theorem adaptive [Nonempty Θ]
    (hm : 0 < m) (hn : 0 < (N : ℝ)) (hC : 0 ≤ C) (ha : 0 < α) (ha' : α < 1)
    (hb : Continuous b) (hT : Continuous T) (hi : Inverse b T gap m C)
    (hx : Sample law b z N X) :
    ∃ est : (J → ℝ) → Y, Measurable est ∧
      Honest law T α (fun ω => region b T (radius (Fintype.card J) N α) (z ω)) ∧
      ∀ θ,
        (∫ ω, dist (est (z ω)) (T θ) ∂law θ) ≤ pointConstant (Fintype.card J) C * rate m N (gap θ) ∧
        (∫ ω, Metric.diam (region b T (radius (Fintype.card J) N α) (z ω)) ∂law θ) ≤
          diameterConstant (Fintype.card J) C α * rate m N (gap θ) := by
  classical
  obtain ⟨s, hs, hnet⟩ := finite_net (isCompact_range hb) (noise_pos hn)
  let l := hs.toFinset.toList
  have he : ∀ u, u ∈ l ↔ u ∈ s := by simp [l]
  have hne : l ≠ [] := by
    obtain ⟨u,hu,_⟩ := hnet (Classical.arbitrary Θ)
    intro hn'
    have := (he u).mpr hu
    simp [hn'] at this
  obtain ⟨pick,hpick,hopt⟩ := measurable_fit hb.measurable l hne
  let h := radius (Fintype.card J) N α
  have hdiam : Measurable (fun ω => Metric.diam (region b T h (z ω))) :=
    (measurable_diameter hb hT h).comp hx.observed
  refine ⟨T ∘ pick, hT.measurable.comp hpick, ⟨?_, hdiam, ?_⟩, ?_⟩
  · intro t
    exact (closed_membership hb hT h t).measurableSet.preimage hx.observed
  · intro θ
    exact honest hn ha ha' hx.observed (X θ) (hx.average θ) (hx.independent θ) (hx.subgaussian θ)
  · intro θ
    have hstat := mean_error hn hx.observed (X θ) (hx.average θ) (hx.independent θ) (hx.subgaussian θ)
    have hmeas : Measurable (fun ω => dist (T (pick (z ω))) (T θ)) :=
      (continuous_id.dist (continuous_const (y := T θ))).measurable.comp
        (hT.measurable.comp (hpick.comp hx.observed))
    exact ⟨point_upper hm hn hC hi (hnet θ) (fun w u hu => (hopt w).2 u ((he u).mpr hu))
        hmeas hstat.1 hstat.2,
      confidence_upper hm hn hC hi hdiam hstat.1 hstat.2⟩

/-- Risk bounds over any nonempty subclass, retaining the original decision space.
Taking the identity embedding and Δ = 0 gives the collision-uniform upper rates. -/
theorem minimax_upper [Nonempty Θ] {Λ : Type*} [Nonempty Λ] (sub : Λ → Θ)
    {Δ : ℝ} (hsub : ∀ a, Δ ≤ gap (sub a))
    (hm : 0 < m) (hn : 0 < (N : ℝ)) (hC : 0 ≤ C) (ha : 0 < α) (ha' : α < 1)
    (hb : Continuous b) (hT : Continuous T) (hi : Inverse b T gap m C)
    (hx : Sample law b z N X) :
    pointMinimax (law ∘ sub) (T ∘ sub) ≤ pointConstant (Fintype.card J) C * rate m N Δ ∧
    diameterMinimax (law ∘ sub) (T ∘ sub) α ≤ diameterConstant (Fintype.card J) C α * rate m N Δ := by
  obtain ⟨est,hest,⟨hmem,hdiam,hcover⟩,hr⟩ := adaptive hm hn hC ha ha' hb hT hi hx
  have hpoint : 0 ≤ pointConstant (Fintype.card J) C := by
    unfold pointConstant meanConstant
    positivity
  have hconf : 0 ≤ diameterConstant (Fintype.card J) C α := by
    unfold diameterConstant meanConstant radiusConstant
    positivity
  let R := fun ω => region b T (radius (Fintype.card J) N α) (z ω)
  have hR : Honest (law ∘ sub) (T ∘ sub) α R := ⟨hmem,hdiam,fun a => hcover (sub a)⟩
  constructor
  · unfold pointMinimax
    apply ciInf_le_of_le _ ⟨est ∘ z,hest.comp hx.observed⟩
    · apply ciSup_le
      intro a
      exact (hr (sub a)).1.trans
        (mul_le_mul_of_nonneg_left (rate_antitone m hn (hsub a)) hpoint)
    · refine ⟨0, ?_⟩
      rintro _ ⟨e,rfl⟩
      exact Real.iSup_nonneg fun _ => integral_nonneg fun _ => dist_nonneg
  · unfold diameterMinimax
    apply ciInf_le_of_le _ ⟨R,hR⟩
    · apply ciSup_le
      intro a
      exact (hr (sub a)).2.trans
        (mul_le_mul_of_nonneg_left (rate_antitone m hn (hsub a)) hconf)
    · refine ⟨0, ?_⟩
      rintro _ ⟨e,rfl⟩
      exact Real.iSup_nonneg fun _ => integral_nonneg fun _ => Metric.diam_nonneg

end Applications

section Products

variable {A J : Type*} [MeasurableSpace A] {N : ℕ}

/-- Coordinate marginals of the i.i.d. sampling law. -/
theorem product_eval (P : Measure A) [IsProbabilityMeasure P] (i : Fin N) :
    (Measure.pi (fun _ : Fin N => P)).map (fun ω => ω i) = P := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  change Measure.pi (fun _ : Fin N => P) (Function.eval i ⁻¹' s) = _
  rw [← Set.univ_pi_update_univ, Measure.pi_pi, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem product_independent (P : Measure A) [IsProbabilityMeasure P] (N : ℕ) :
    iIndepFun (fun i (ω : Fin N → A) => ω i) (Measure.pi (fun _ : Fin N => P)) := by
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).mpr ?_
  simp_rw [product_eval]
  exact Measure.map_id

def population (P : Θ → Measure A) (φ : J → A → ℝ) (θ : Θ) (j : J) : ℝ :=
  ∫ x, φ j x ∂P θ

def empirical (φ : J → A → ℝ) (ω : Fin N → A) (j : J) : ℝ :=
  (∑ i, φ j (ω i)) / N

def centered (P : Θ → Measure A) (φ : J → A → ℝ)
    (θ : Θ) (j : J) (i : Fin N) (ω : Fin N → A) : ℝ :=
  population P φ θ j - φ j (ω i)

/-- Instantiate the concentration hypotheses for *any* finite bank of bounded
measurable features on independent observations. -/
theorem iid_sample (P : Θ → Measure A) [∀ θ, IsProbabilityMeasure (P θ)]
    (φ : J → A → ℝ) (hφ : ∀ j, Measurable (φ j)) (hbound : ∀ j x, |φ j x| ≤ 1)
    (hn : 0 < (N : ℝ)) :
    Sample (fun θ => Measure.pi (fun _ : Fin N => P θ))
      (population P φ) (empirical φ) N (centered P φ) := by
  constructor
  · apply measurable_pi_lambda
    intro j
    unfold empirical
    exact (Finset.measurable_sum _ (fun i _ => (hφ j).comp (measurable_pi_apply i))).div_const _
  · intro θ ω j
    unfold centered empirical
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · intro θ j
    exact (product_independent (P θ) N).comp (fun _ a => population P φ θ j - φ j a)
      (fun _ => measurable_const.sub (hφ j))
  · intro θ j i
    have hmgf := Bounded.centered_subgaussian (P θ) (φ j) (hφ j) (hbound j)
    exact HasSubgaussianMGF.of_map (X := fun a => population P φ θ j - φ j a)
      (measurable_pi_apply i).aemeasurable (by rw [product_eval]; exact hmgf)

/-- The measurable phases can be the linear forms ω_jᵀy of the paper. -/
theorem cosine_sample (P : Θ → Measure A) [∀ θ, IsProbabilityMeasure (P θ)]
    (u : J → A → ℝ) (hu : ∀ j, Measurable (u j)) (hn : 0 < (N : ℝ)) :
    let φ := fun j x => Real.cos (u j x)
    Sample (fun θ => Measure.pi (fun _ : Fin N => P θ))
      (population P φ) (empirical φ) N (centered P φ) :=
  iid_sample P _ (fun j => Real.continuous_cos.measurable.comp (hu j))
    (fun _ _ => Real.abs_cos_le_one _) hn


variable [Fintype J] [Nonempty J] [Nonempty Θ]
variable [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
variable [MeasurableSpace Y] [BorelSpace Y]
variable {m : ℕ} {C α Δ : ℝ} {T : Θ → Y} {gap : Θ → ℝ}
variable (P : Θ → Measure A) [∀ θ, IsProbabilityMeasure (P θ)]
variable (u : J → A → ℝ) (hu : ∀ j, Measurable (u j))

/-- Cosine bank indexed by the finite type J with frequency phases u. -/
def cosine (u : J → A → ℝ) (j : J) (x : A) : ℝ := Real.cos (u j x)

include hu

/-- Theorem 1(ii) and Theorem 2(ii) from inverse stability. Both procedures are
defined on the full parameter space, and the bounds hold at every sample size.
The confidence diameter bound on the third line after `Honest` is deterministic. -/
theorem cosine_adaptive
    (hm : 0 < m) (hn : 0 < (N : ℝ)) (hC : 0 ≤ C) (ha : 0 < α) (ha' : α < 1)
    (hb : Continuous (population P (cosine u))) (hT : Continuous T)
    (hi : Inverse (population P (cosine u)) T gap m C) :
    let law := fun θ => Measure.pi (fun _ : Fin N => P θ)
    let h := radius (Fintype.card J) N α
    let z := empirical (N := N) (cosine u)
    let R := fun ω => region (population P (cosine u)) T h (z ω)
    ∃ est : (J → ℝ) → Y, Measurable est ∧
      Honest law T α R ∧
      (∀ U : Set Y, IsOpen U → MeasurableSet {ω | (R ω ∩ U).Nonempty}) ∧
      (∀ ω, Metric.diam (R ω) ≤ min (Metric.diam (range T)) (C * (2*h)^(1/(m : ℝ)))) ∧
      ∀ θ,
        (∫ ω, dist (est (z ω)) (T θ) ∂law θ) ≤ pointConstant (Fintype.card J) C * rate m N (gap θ) ∧
        (∫ ω, Metric.diam (R ω) ∂law θ) ≤
          diameterConstant (Fintype.card J) C α * rate m N (gap θ) := by
  have hx := cosine_sample P u hu hn
  obtain ⟨est,hest,hcover,hmean⟩ := adaptive hm hn hC ha ha' hb hT hi hx
  refine ⟨est,hest,hcover,?_,?_,hmean⟩
  · intro U ho
    exact (measurable_hit hb hT _ ho).preimage hx.observed
  · intro ω
    exact diameter_global (isCompact_range hT).isBounded hC (by positivity)
      (Real.sqrt_nonneg _) hi.holder _

set_option maxHeartbeats 1000000 in
/-- The minimax upper bounds of Theorem 2(iii) on every nonempty separated
subclass, conditional on the inverse theorem. Take Λ to be the subtype of Θ
defined by the threshold and sub to be its inclusion. -/
theorem cosine_upper {Λ : Type*} [Nonempty Λ] (sub : Λ → Θ) (hsub : ∀ a, Δ ≤ gap (sub a))
    (hm : 0 < m) (hn : 0 < (N : ℝ)) (hC : 0 ≤ C) (ha : 0 < α) (ha' : α < 1)
    (hb : Continuous (population P (cosine u))) (hT : Continuous T)
    (hi : Inverse (population P (cosine u)) T gap m C) :
    let law := fun a => Measure.pi (fun _ : Fin N => P (sub a))
    pointMinimax law (T ∘ sub) ≤ pointConstant (Fintype.card J) C * rate m N Δ ∧
    diameterMinimax law (T ∘ sub) α ≤ diameterConstant (Fintype.card J) C α * rate m N Δ :=
  minimax_upper sub hsub hm hn hC ha ha' hb hT hi (cosine_sample P u hu hn)

/-- The collision-uniform upper bounds of Theorem 1(iii) and the point-estimation
corollary require only the global Hölder modulus. -/
theorem cosine_global
    (hm : 0 < m) (hn : 0 < (N : ℝ)) (hC : 0 ≤ C) (ha : 0 < α) (ha' : α < 1)
    (hb : Continuous (population P (cosine u))) (hT : Continuous T)
    (hi : ∀ θ θ', dist (T θ) (T θ') ≤ C *
      dist (population P (cosine u) θ) (population P (cosine u) θ') ^ (1 / (m : ℝ))) :
    let law := fun θ => Measure.pi (fun _ : Fin N => P θ)
    pointMinimax law T ≤ pointConstant (Fintype.card J) C * (N : ℝ) ^ (-(1 / (2 * (m : ℝ)))) ∧
    diameterMinimax law T α ≤
      diameterConstant (Fintype.card J) C α * (N : ℝ) ^ (-(1 / (2 * (m : ℝ)))) := by
  have hinv : Inverse (population P (cosine u)) T (fun _ => 0) m C :=
    ⟨hi,fun _ hp => (lt_irrefl _ hp).elim⟩
  have h := cosine_upper P u hu id (fun _ => le_rfl) hm hn hC ha ha' hb hT hinv
  dsimp only at h
  rw [rate_collision hm hn (edge_pos m hn).le, edge_eq m hn] at h
  exact h

end Products

end Calibration.Upper
