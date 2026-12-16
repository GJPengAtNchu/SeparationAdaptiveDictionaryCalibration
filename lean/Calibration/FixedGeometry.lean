import Calibration.Branches
import Calibration.Information

/-!
# Fixed perturbations beyond the analytic branch interval

For a pair of finite disjoint lists every cross difference is bounded
away from zero. Consequently all four target distances have order s.
This does not use an ordering, a root continuation, or a prescribed
matching between the two lists.
-/

noncomputable section
namespace Calibration.FixedGeometry
open Real Set Filter Directions Metrics Targets Support Angles Cancellation
open scoped Topology

variable {m n : ℕ} [NeZero m] {g η : ℝ} {x y : Fin m → ℝ}

omit [NeZero m] in
private theorem cross_bounds (hd : ∀ i j, x i ≠ y j) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ i j, |x i - y j| ∈ Icc l L := by
  have h₁ : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i j, d ≤ |x i - y j| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [Ioc_mem_nhdsGT (abs_pos.mpr (sub_ne_zero.mpr (hd i j)))] with _ hd'
    exact hd'.2
  have h₂ : ∀ᶠ d : ℝ in atTop, ∀ i j, |x i - y j| ≤ d :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_ge_atTop _
  have hp : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨l,hl,hlo⟩ := (hp.and h₁).exists
  obtain ⟨L,hL,hup⟩ := ((eventually_gt_atTop (0:ℝ)).and h₂).exists
  exact ⟨l,L,hl,hL,fun i j => ⟨hlo i j,hup i j⟩⟩

/-- Common constants for bottleneck distances and Hausdorff distances in
the actual target spaces, including lists with repeated entries. -/
structure Four (D D' : Fin m → Vec n) (c C s : ℝ) : Prop where
  factors : dist (factorMultiset D) (factorMultiset D') ∈ Icc (c*s) (C*s)
  rays : dist (rayMultiset D) (rayMultiset D') ∈ Icc (c*s) (C*s)
  factorSupport : dist (factorSet D) (factorSet D') ∈ Icc (c*s) (C*s)
  raySupport : dist (raySet D) (raySet D') ∈ Icc (c*s) (C*s)

theorem disjoint (hn : 2 ≤ n) (hg : 0 < g) (hd : ∀ i j, x i ≠ y j) :
    ∃ S c C : ℝ, 0 < S ∧ 0 < c ∧ 0 < C ∧ ∀ s ∈ Ioc 0 S,
      Four (path hn g s x) (path hn g s y) c C s := by
  obtain ⟨l,L,hl,hL,hxy⟩ := cross_bounds hd
  let k := √2 * g^2
  have hk : 0 < k := by unfold k; positivity
  let c := min k 1 * (2/π) * l
  let C := max k 1 * L
  refine ⟨(π/2)/L,c,C,by positivity,by unfold c; positivity,by unfold C; positivity,?_⟩
  intro s hs
  have hs' := (le_div_iff₀ hL).mp hs.2
  have hp := hs.1
  have compare (A B : Fin m → Factors n) (K : ℝ) (hK : K ∈ Icc (min k 1) (max k 1))
      (heq : ∀ i j, dist (A i) (B j) = K * |sin (s*x i - s*y j)|) :
      dist (multisetTarget A) (multisetTarget B) ∈ Icc (c*s) (C*s) ∧
      dist (asSet A) (asSet B) ∈ Icc (c*s) (C*s) := by
    have hc (i j : Fin m) : dist (A i) (B j) ∈ Icc (c*s) (C*s) := by
      have hdiff : |s*x i - s*y j| = s * |x i - y j| := by rw [← mul_sub,abs_mul,abs_of_pos hp]
      have hu : |s*x i - s*y j| ≤ s * L := by
        rw [hdiff]
        exact mul_le_mul_of_nonneg_left (hxy i j).2 hp.le
      have hlo := mul_abs_le_abs_sin (hu.trans hs')
      rw [hdiff] at hlo
      rw [heq]
      constructor
      · calc
          c * s = min k 1 * (2/π * (s*l)) := by unfold c; ring
          _ ≤ min k 1 * (2/π * (s*|x i - y j|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hxy i j).1 hp.le) (by positivity)) (by positivity)
          _ ≤ _ := mul_le_mul hK.1 hlo (by positivity) ((by positivity : 0 ≤ min k 1).trans hK.1)
      · exact (mul_le_mul hK.2 (abs_sin_le_abs.trans hu) (by positivity)
          (by positivity)).trans_eq (by unfold C; ring)
    have lo := set_lower (A := A) (B := B) (0:Fin m) (fun j => (hc 0 j).1)
    have hi : multisetLoss A B ≤ C*s := match_le (Equiv.refl _) (fun i => (hc i i).2)
    rw [multiset_dist,asSet_dist]
    exact ⟨⟨lo.trans (set_le A B),hi⟩,⟨lo,(set_le A B).trans hi⟩⟩
  have hf := compare (factor ∘ path hn g s x) (factor ∘ path hn g s y) k
    ⟨min_le_left _ _,le_max_left _ _⟩ (fun i j => factor_angle hn g _ _)
  have hr := compare (ray ∘ path hn g s x) (ray ∘ path hn g s y) 1
    ⟨min_le_right _ _,le_max_right _ _⟩ (fun i j => ray_angle hn hg _ _)
  exact ⟨hf.1,hr.1,hf.2,hr.2⟩

/-- Fixed-shift corollary. Both exact moment matching and the geometric
premise hold for any real factorization of the shifted polynomial. -/
theorem shifted (hn : 2 ≤ n) (hg : 0 < g) (hne : η ≠ 0)
    (hshift : rootPoly y = rootPoly x + Polynomial.C η) :
    (∀ j : ℕ, j < m → ∑ i, (x i)^j = ∑ i, (y i)^j) ∧
    ∃ S c C : ℝ, 0 < S ∧ 0 < c ∧ 0 < C ∧ ∀ s ∈ Ioc 0 S,
      Four (path hn g s x) (path hn g s y) c C s := by
  exact ⟨fun _ hj => power_sum_match hshift hj,
    disjoint hn hg (fun i j => (Calibration.Branches.disjoint_roots hshift hne j i).symm)⟩


section Feature
open MeasureTheory Upper Likelihood

variable {Θ Ω V Y J : Type*} [MeasurableSpace Ω] [MeasureSpace V]
    [MetricSpace Y] [Fintype J] [Nonempty J]
    (P : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (u : J → Ω → ℝ) (hu : ∀ j, Measurable (u j))

omit [∀ θ, IsProbabilityMeasure (P θ)] [Nonempty J] in
/-- The global inverse alone gives the lower feature order on this path. -/
theorem lower_feature {T : Θ → Y} {gap : Θ → ℝ} {C c s : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hs : 0 < s)
    (hi : Inverse (population P (cosine u)) T gap m C)
    (i j : Θ) (hd : c * s ≤ dist (T i) (T j)) :
    (c / C)^m * s^m ≤ dist (population P (cosine u) i) (population P (cosine u) j) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h := hd.trans (hi.holder i j)
  rw [← mul_pow,div_mul_eq_mul_div,← Real.rpow_natCast,
    ← Real.le_rpow_inv_iff_of_pos (by positivity) dist_nonneg hm,div_le_iff₀ hC,mul_comm _ C]
  simpa only [one_div] using h

include hu

/-- A maximizing coordinate, pulled back through whitening, provides the
integrable witness required by Cancellation.fixed_pearson_limit. -/
theorem witness {T : Θ → Y} {gap : Θ → ℝ} {C c s : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hs : 0 < s)
    (hi : Inverse (population P (cosine u)) T gap m C)
    (i j : Θ) (hd : c * s ≤ dist (T i) (T j))
    (e : Ω ≃ᵐ V) {F G : V → ℝ}
    (hF : Density ((P i).map e) F) (hG : Density ((P j).map e) G) :
    ∃ φ : V → ℝ, (∀ z, |φ z| ≤ 1) ∧ Integrable (fun z => (F z - G z) * φ z) ∧
      (c / C)^m * s^m ≤ |∫ z, (F z - G z) * φ z| := by
  let b := population P (cosine u)
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => nndist (b i k) (b j k))
  have hlow : (c / C)^m * s^m ≤ dist (b i) (b j) := lower_feature P u hC hc hs hi i j hd
  rw [dist_pi_def, hk] at hlow
  change _ ≤ dist (b i k) (b j k) at hlow
  rw [Real.dist_eq] at hlow
  let φ := fun z => cosine u k (e.symm z)
  have hb (z : V) : |φ z| ≤ 1 := abs_cos_le_one _
  have hφ : Measurable φ := Real.continuous_cos.measurable.comp ((hu k).comp e.symm.measurable)
  have hint (θ : Θ) {f : V → ℝ} (hf : Density ((P θ).map e) f) :
      Integrable (fun z => f z * φ z) ∧ (∫ z, f z * φ z) = b θ k := by
    haveI : IsProbabilityMeasure ((P θ).map e) := isProbabilityMeasure_map e.measurable.aemeasurable
    constructor
    · apply (hf.integrable_iff φ).mp
      exact (integrable_const (1:ℝ)).mono' hφ.aestronglyMeasurable
        (ae_of_all _ (fun z => by rw [Real.norm_eq_abs]; exact hb z))
    · rw [← hf.integral,integral_map_equiv]
      simp only [φ,e.symm_apply_apply,b,population]
  obtain ⟨hf,hef⟩ := hint i hF
  obtain ⟨hg,heg⟩ := hint j hG
  refine ⟨φ,hb,?_,?_⟩
  · simp only [sub_mul]
    exact hf.sub hg
  · simp only [sub_mul]
    rw [integral_sub hf hg,hef,heg]
    exact hlow

/-- Fixed perturbation, realized by any parameter pair in the model.
All small scales share a single positive witness constant. -/
theorem shifted_witness (hn : 2 ≤ n) (hg : 0 < g) (hne : η ≠ 0)
    (hshift : rootPoly y = rootPoly x + Polynomial.C η)
    (D : Θ → Fin m → Vec n) {gap : Θ → ℝ} {C : ℝ} (hC : 0 < C)
    (hi : Inverse (population P (cosine u)) (fun i => factorMultiset (D i)) gap m C)
    (e : Ω ≃ᵐ V) :
    ∃ S c : ℝ, 0 < S ∧ 0 < c ∧ ∀ s ∈ Ioc 0 S, ∀ i j : Θ,
      D i = path hn g s x → D j = path hn g s y →
      ∀ F G : V → ℝ, Density ((P i).map e) F → Density ((P j).map e) G →
      ∃ φ : V → ℝ, (∀ z, |φ z| ≤ 1) ∧ Integrable (fun z => (F z - G z) * φ z) ∧
        c * s^m ≤ |∫ z, (F z - G z) * φ z| := by
  obtain ⟨S,c,_,hS,hc,_,h⟩ := (shifted hn hg hne hshift).2
  refine ⟨S,(c/C)^m,hS,by positivity,?_⟩
  intro s hs i j hdi hdj F G hF hG
  apply witness P u hu hC hc hs.1 hi i j _ e hF hG
  rw [hdi,hdj]
  exact (h s hs).factors.1

end Feature
end Calibration.FixedGeometry
