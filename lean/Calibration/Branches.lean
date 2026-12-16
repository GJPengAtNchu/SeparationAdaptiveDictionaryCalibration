import Calibration.Roots
import Calibration.Angles
import Calibration.Targets
import Calibration.Support

/-!
# Uniform root displacements for Section 5

A shift in the constant coefficient of a monic polynomial gives an exact
product identity at each perturbed root. Continuity keeps all off-diagonal
factors uniformly away from zero. This argument needs no derivative bound
on the root branches.
-/

noncomputable section
namespace Calibration.Branches

open Calibration.Cancellation Filter Set
open scoped Topology

variable {m : ℕ} {h y : Fin m → ℝ} {η H δ : ℝ}

/-- Evaluation at the i-th perturbed root separates the displacement from
the product of the other distances. This also proves disjointness when η ≠ 0. -/
theorem product_identity (shift : rootPoly y = rootPoly h + Polynomial.C η)
    (i : Fin m) :
    |h i - y i| * (∏ j ∈ Finset.univ.erase i, |y i - h j|) = |η| := by
  have hzero : (rootPoly y).eval (y i) = 0 := by
    rw [rootPoly, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [shift, Polynomial.eval_add, Polynomial.eval_C, rootPoly, Polynomial.eval_prod] at hzero
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hzero
  rw [abs_sub_comm (h i), Finset.mul_prod_erase _ (fun j => |y i - h j|) (Finset.mem_univ i),
    ← Finset.abs_prod, eq_neg_of_add_eq_zero_left hzero, abs_neg]

/-- Every root of the perturbed polynomial is distinct from every unperturbed
root for a fixed nonzero shift, even outside a small neighborhood of zero. -/
theorem disjoint_roots (shift : rootPoly y = rootPoly h + Polynomial.C η)
    (hne : η ≠ 0) (i j : Fin m) : y i ≠ h j := by
  intro heq
  have hzero (x : Fin m → ℝ) (k : Fin m) : (rootPoly x).eval (x k) = 0 := by
    rw [rootPoly, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  have hw := hzero y i
  rw [shift, heq, Polynomial.eval_add, hzero h j, Polynomial.eval_C, zero_add] at hw
  exact hne hw

/-- Two-sided displacement constants explicit in a reference gap and a
common magnitude bound. Only the list h requires an initial separation. -/
theorem displacement (shift : rootPoly y = rootPoly h + Polynomial.C η)
    (hH : 0 < H) (hδ : 0 < δ)
    (hb : ∀ i, |h i| ≤ H) (yb : ∀ i, |y i| ≤ H)
    (hgap : ∀ i j, i ≠ j → δ ≤ |h i - h j|)
    (hclose : ∀ i, |h i - y i| ≤ δ / 2) (i : Fin m) :
    ((2 * H) ^ (m - 1))⁻¹ * |η| ≤ |h i - y i| ∧
    |h i - y i| ≤ ((δ / 2) ^ (m - 1))⁻¹ * |η| := by
  have hcard : (Finset.univ.erase i).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hu : (∏ j ∈ Finset.univ.erase i, |y i - h j|) ≤ (2 * H) ^ (m - 1) := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => by
      linarith [abs_sub (y i) (h j), yb i, hb j])
  have hl : (δ / 2) ^ (m - 1) ≤ ∏ j ∈ Finset.univ.erase i, |y i - h j| := by
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by positivity) (fun j hj => ?_)
    have hne := (Finset.mem_erase.mp hj).1
    linarith [hgap i j hne.symm, hclose i, abs_sub_le (h i) (y i) (h j)]
  rw [inv_mul_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity),
    ← product_identity shift i]
  constructor
  · rw [mul_comm ((2 * H) ^ (m - 1))]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  · rw [mul_comm ((δ / 2) ^ (m - 1))]
    exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)


/-- A finite injective real list has a strictly positive uniform separation. -/
theorem reference_gap (hinj : Function.Injective h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → δ ≤ |h i - h j| := by
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → δ ≤ |h i - h j| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne => (hne hij).elim
    have hp := abs_pos.mpr (sub_ne_zero.mpr (hinj.ne hij))
    filter_upwards [Ioc_mem_nhdsGT hp] with _ hδ
    exact fun _ => hδ.2
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact (hpos.and hsmall).exists

/-- The displacement estimate is uniform on a neighborhood of zero for any
continuous family of exact factorizations through an injective list. -/
theorem uniform_of_continuous (hinj : Function.Injective h) (x : ℝ → Fin m → ℝ)
    (hx : x 0 = h) (hc : ∀ i, ContinuousAt (fun w => x w i) 0)
    (he : ∀ᶠ w in 𝓝 (0 : ℝ), rootPoly (x w) = rootPoly h + Polynomial.C w) :
    ∃ H δ l L η₀ : ℝ, 0 < H ∧ 0 < δ ∧ 0 < l ∧ 0 < L ∧ 0 < η₀ ∧
      ∀ w : ℝ, |w| ≤ η₀ →
        rootPoly (x w) = rootPoly h + Polynomial.C w ∧
        Angles.Branches h (x w) H δ l L w := by
  obtain ⟨δ, hδ, hgap⟩ := reference_gap hinj
  have hlarge : ∀ᶠ K : ℝ in atTop, ∀ i, |h i| ≤ K :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  obtain ⟨K, hK, hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and hlarge).exists
  let H := K + δ / 2
  let l := ((2 * H) ^ (m - 1))⁻¹
  let L := ((δ / 2) ^ (m - 1))⁻¹
  have hH : 0 < H := by unfold H; positivity
  have hl : 0 < l := by unfold l; positivity
  have hL : 0 < L := by unfold L; positivity
  have hb' (i : Fin m) : |h i| ≤ H := by unfold H; linarith [hb i]
  have small : ∀ᶠ w in 𝓝 (0 : ℝ), L * |w| ≤ δ / 4 := by
    have ht : ContinuousAt (fun w => L * |w|) (0 : ℝ) := by fun_prop
    exact (ht.eventually (gt_mem_nhds (show L * |(0 : ℝ)| < δ / 4 by
      simp; positivity))).mono fun _ hw => le_of_lt hw
  have close : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ i, |h i - x w i| ≤ δ / 2 := by
    refine eventually_all.mpr fun i => ?_
    have ht : ContinuousAt (fun w => |h i - x w i|) 0 :=
      (continuousAt_const.sub (hc i)).abs
    exact (ht.eventually (gt_mem_nhds (show |h i - x 0 i| < δ / 2 by
      rw [hx, sub_self, abs_zero]; positivity))).mono fun _ hw => le_of_lt hw
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (he.and (small.and close))
  refine ⟨H, δ, l, L, r / 2, hH, hδ, hl, hL, by positivity, ?_⟩
  intro w hw
  have hmem : w ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  obtain ⟨hshift, hsmall, hclose⟩ := hball hmem
  have hy (i : Fin m) : |x w i| ≤ H := by
    unfold H
    linarith [hb i, hclose i, abs_sub_abs_le_abs_sub (x w i) (h i), abs_sub_comm (h i) (x w i)]
  have hd := displacement hshift hH hδ hb' hy hgap hclose
  exact ⟨hshift, hb', hy, hgap, fun i => (hd i).1, fun i => (hd i).2, hsmall⟩

/-- Uniform root families for both signs of η, constructed from an
arbitrary injective reference list by the real inverse function theorem. -/
theorem uniform (hm : 0 < m) (h : Fin m → ℝ) (hinj : Function.Injective h) :
    ∃ (x : ℝ → Fin m → ℝ) (H δ l L η₀ : ℝ),
      x 0 = h ∧ 0 < H ∧ 0 < δ ∧ 0 < l ∧ 0 < L ∧ 0 < η₀ ∧
        ∀ w : ℝ, |w| ≤ η₀ →
          rootPoly (x w) = rootPoly h + Polynomial.C w ∧
          Angles.Branches h (x w) H δ l L w := by
  obtain ⟨x, hx, hc, he⟩ := Roots.branches hm h hinj
  obtain ⟨H, δ, l, L, η₀, hu⟩ := uniform_of_continuous hinj x hx hc (he.mono fun _ hw => hw.1)
  exact ⟨x, H, δ, l, L, η₀, hx, hu⟩

/-- A continuous branch of exact factorizations is real analytic near zero.
The branch agrees locally with the analytic inverse of the negative polynomial. -/
theorem analytic_branch (hinj : Function.Injective h) (x : ℝ → Fin m → ℝ)
    (hx : x 0 = h) (hc : ∀ i, ContinuousAt (fun w => x w i) 0)
    (he : ∀ᶠ w in 𝓝 (0 : ℝ), rootPoly (x w) = rootPoly h + Polynomial.C w)
    (i : Fin m) :
    AnalyticAt ℝ (fun w => x w i) 0 := by
  let f := fun t => -(rootPoly h).eval t
  have hf : HasStrictDerivAt f (-(Polynomial.derivative (rootPoly h)).eval (h i)) (h i) :=
    ((rootPoly h).hasStrictDerivAt (h i)).neg
  have hn := neg_ne_zero.mpr (Roots.simple h hinj i)
  have hf' := hf.hasStrictFDerivAt_equiv hn
  have ha : AnalyticAt ℝ f (h i) := by
    have hprod : AnalyticAt ℝ (fun t => ∏ j, (t - h j)) (h i) :=
      Finset.univ.analyticAt_prod (f := fun j t => t - h j)
        (fun j _ => analyticAt_id.sub analyticAt_const)
    simpa only [f, rootPoly, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using hprod.neg
  have h_inv := (hf'.toPartialHomeomorph f).analyticAt_symm'
    hf'.mem_toPartialHomeomorph_source ha hf'.hasFDerivAt.fderiv
  have hzero : f (h i) = 0 := by simp [f, Roots.at_root]
  change AnalyticAt ℝ (hf'.localInverse f _ _) (f (h i)) at h_inv
  rw [hzero] at h_inv
  apply h_inv.congr
  have ht : Tendsto (fun w => x w i) (𝓝 0) (𝓝 (h i)) := by
    simpa only [ContinuousAt, hx] using hc i
  filter_upwards [he, ht.eventually hf'.eventually_left_inverse] with w hw hleft
  have hw' : f (x w i) = w := by
    have h0 := Roots.at_root (x w) i
    rw [hw, Polynomial.eval_add, Polynomial.eval_C] at h0
    exact (neg_eq_iff_add_eq_zero.mpr h0)
  rw [hw'] at hleft
  exact hleft

/-- Uniform version retaining analyticity, exact factorization and the
quantitative branch conditions on the same closed perturbation interval. -/
theorem uniform_analytic (hm : 0 < m) (h : Fin m → ℝ) (hinj : Function.Injective h) :
    ∃ (x : ℝ → Fin m → ℝ) (H δ l L η₀ : ℝ),
      x 0 = h ∧ 0 < H ∧ 0 < δ ∧ 0 < l ∧ 0 < L ∧ 0 < η₀ ∧
        ∀ w : ℝ, |w| ≤ η₀ →
          (∀ i, AnalyticAt ℝ (fun u => x u i) w) ∧
          rootPoly (x w) = rootPoly h + Polynomial.C w ∧
          Angles.Branches h (x w) H δ l L w := by
  obtain ⟨x, hx, hc, he⟩ := Roots.branches hm h hinj
  have exactRoots := he.mono fun _ hw => hw.1
  obtain ⟨H, δ, l, L, η₀, hH, hδ, hl, hL, hη₀, hu⟩ :=
    uniform_of_continuous hinj x hx hc exactRoots
  have ha : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ i, AnalyticAt ℝ (fun u => x u i) w :=
    eventually_all.mpr fun i =>
      (analytic_branch hinj x hx hc exactRoots i).eventually_analyticAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ha
  refine ⟨x, H, δ, l, L, min η₀ (r/2), hx, hH, hδ, hl, hL, by positivity, ?_⟩
  intro w hw
  obtain ⟨hw₀, hwr⟩ := le_min_iff.mp hw
  refine ⟨hball ?_, hu w hw₀⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  linarith

section Geometry

open Calibration.Directions Calibration.Metrics Calibration.Targets Calibration.Support
open Real

variable {n : ℕ} [NeZero m]

/-- Simultaneous two-parameter bounds in the four metric target spaces.
The pair carries two internal factor gaps and four cross-dictionary distances. -/
structure Geometry (hm : 2 ≤ m) (D D' : Fin m → Vec n) (g a A c C s w : ℝ) : Prop where
  gain : ∀ i, ‖D i‖ = g ∧ ‖D' i‖ = g
  gap : factorGap hm D ∈ Icc (a * s) (A * s)
  gap' : factorGap hm D' ∈ Icc (a * s) (A * s)
  factors : dist (factorMultiset D) (factorMultiset D') ∈ Icc (c*s*|w|) (C*s*|w|)
  rays : dist (rayMultiset D) (rayMultiset D') ∈ Icc (c*s*|w|) (C*s*|w|)
  factorSupport : dist (factorSet D) (factorSet D') ∈ Icc (c*s*|w|) (C*s*|w|)
  raySupport : dist (raySet D) (raySet D') ∈ Icc (c*s*|w|) (C*s*|w|)

/-- Explicit constants for both gaps and all four resolutions. -/
theorem geometry {l L s g : ℝ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hg : 0 < g) (hs : 0 < s) (hsH : s * (2*H) ≤ π/2)
    (hb : Angles.Branches h y H δ l L η) :
    Geometry hm (Angles.path hn g s h) (Angles.path hn g s y) g
      (√2 * g^2 * (δ / π)) (√2 * g^2 * (2 * H))
      (min (√2 * g^2 * (2/π) * l) (1 * (2/π) * l))
      (max (√2 * g^2 * L) (1 * L)) s η := by
  have hgap := Angles.internal hn hs hsH hb g
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have ⟨hf, hr⟩ := Angles.four_targets hn hg hs hsH hb
  have bounds (x z : Fin m → Factors n) (K c C : ℝ)
      (hc : c ≤ K * (2/π) * l) (hC : K * L ≤ C)
      (hres : Angles.Resolution x z K l L s η) :
      dist (multisetTarget x) (multisetTarget z) ∈ Icc (c*s*|η|) (C*s*|η|) ∧
      dist (asSet x) (asSet z) ∈ Icc (c*s*|η|) (C*s*|η|) := by
    have lo := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hs.le)
      (abs_nonneg η)).trans hres.1
    have hi := hres.2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hs.le) (abs_nonneg η))
    rw [multiset_dist, asSet_dist]
    exact ⟨⟨lo.trans hres.2.1, hi⟩, ⟨lo, hres.2.1.trans hi⟩⟩
  have hF := bounds _ _ _ _ _ (min_le_left _ (1 * (2/π) * l)) (le_max_left _ (1*L)) hf
  have hR := bounds _ _ _ _ _ (min_le_right (√2 * g^2 * (2/π) * l) _)
    (le_max_right (√2 * g^2 * L) _) hr
  refine ⟨fun k => ⟨Angles.path_gain hn hg s h k, Angles.path_gain hn hg s y k⟩,
    ⟨(le_gap hm _).mpr (fun u v huv => (hgap u v huv).1.1),
      (gap_le hm _ hij).trans (hgap i j hij).1.2⟩,
    ⟨(le_gap hm _).mpr (fun u v huv => (hgap u v huv).2.1),
      (gap_le hm _ hij).trans (hgap i j hij).2.2⟩,
    hF.1, hR.1, hF.2, hR.2⟩

/-- Equations eq:match, eq:sep-path-gap and eq:lowersep with a single
root family and common constants on the two-parameter rectangle. -/
theorem angular_family (hm : 2 ≤ m) (hn : 2 ≤ n) {g : ℝ} (hg : 0 < g)
    (h : Fin m → ℝ) (hinj : Function.Injective h) :
    ∃ (x : ℝ → Fin m → ℝ) (S η₀ a A c C : ℝ),
      x 0 = h ∧ 0 < S ∧ 0 < η₀ ∧ 0 < a ∧ 0 < A ∧ 0 < c ∧ 0 < C ∧
      ∀ w : ℝ, |w| ≤ η₀ →
        (∀ i, AnalyticAt ℝ (fun u => x u i) w) ∧
        rootPoly (x w) = rootPoly (x 0) + Polynomial.C w ∧
        (∀ k : ℕ, k < m → ∑ i, (x 0 i) ^ k = ∑ i, (x w i) ^ k) ∧
        ∀ s ∈ Ioc 0 S,
          Geometry hm (Angles.path hn g s (x 0)) (Angles.path hn g s (x w)) g a A c C s w := by
  obtain ⟨x, H, δ, l, L, η₀, hx, hH, hδ, hl, hL, hη, hu⟩ :=
    uniform_analytic (by omega) h hinj
  refine ⟨x, (π/2)/(2*H), η₀, √2 * g^2 * (δ / π), √2 * g^2 * (2 * H),
      min (√2 * g^2 * (2/π) * l) (1 * (2/π) * l), max (√2 * g^2 * L) (1 * L),
      hx, by positivity, hη, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro w hw
  obtain ⟨ha, he, hb⟩ := hu w hw
  rw [hx]
  refine ⟨ha, he, (fun _ hk => power_sum_match he hk), ?_⟩
  intro s hs
  exact geometry hm hn hg hs.1 ((le_div_iff₀ (by positivity)).mp hs.2) hb

/-- Explicit realization of the geometry part of the lower-bound alternatives.
Any of the four target metrics can be used, also through an isometric embedding
into the attainable range. Only the realization of each model parameter and
its law is left to the caller. -/
theorem realize {Θ T P : Type*} [PseudoMetricSpace T] {g S η₀ a A c C : ℝ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hη₀ : 0 < η₀)
    (x : ℝ → Fin m → ℝ)
    (hgeom : ∀ w : ℝ, |w| ≤ η₀ → ∀ s ∈ Ioc 0 S,
      Geometry hm (Angles.path hn g s (x 0)) (Angles.path hn g s (x w)) g a A c C s w)
    (D : Θ → Fin m → Vec n) (target : Θ → T)
    (law : Θ → P) (family : ℝ → ℝ → P)
    (hmodel : ∀ s ∈ Ioc 0 S, ∀ w ∈ Icc 0 η₀, ∃ i,
      D i = Angles.path hn g s (x w) ∧ law i = family s w)
    (hmetric : ∀ i j, dist (target i) (target j) ∈
      ({dist (factorMultiset (D i)) (factorMultiset (D j)),
        dist (rayMultiset (D i)) (rayMultiset (D j)),
        dist (factorSet (D i)) (factorSet (D j)),
        dist (raySet (D i)) (raySet (D j))} : Set ℝ)) :
    ∀ s ∈ Ioc 0 S, ∀ w ∈ Ioc 0 η₀, ∃ i j,
      a*s ≤ factorGap hm (D i) ∧ a*s ≤ factorGap hm (D j) ∧
      c*s*w ≤ dist (target i) (target j) ∧ law i = family s 0 ∧ law j = family s w := by
  intro s hs w hw
  obtain ⟨i, hi, hi'⟩ := hmodel s hs 0 ⟨le_rfl, hη₀.le⟩
  obtain ⟨j, hj, hj'⟩ := hmodel s hs w (Ioc_subset_Icc_self hw)
  have bounds := hgeom w ((abs_of_pos hw.1).le.trans hw.2) s hs
  have metric := hmetric i j
  rw [hi, hj] at metric
  refine ⟨i, j, hi.symm ▸ bounds.gap.1, hj.symm ▸ bounds.gap'.1, ?_, hi', hj'⟩
  have hd : dist (target i) (target j) ∈ Icc (c*s*|w|) (C*s*|w|) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at metric
    rcases metric with h | h | h | h
    · exact h.symm ▸ bounds.factors
    · exact h.symm ▸ bounds.rays
    · exact h.symm ▸ bounds.factorSupport
    · exact h.symm ▸ bounds.raySupport
  rw [abs_of_pos hw.1] at hd
  exact hd.1

end Geometry

end Calibration.Branches
