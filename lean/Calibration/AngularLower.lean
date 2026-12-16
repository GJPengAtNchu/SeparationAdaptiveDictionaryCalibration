import Calibration.Information
import Calibration.Branches

/-!
# Angular alternatives and both minimax criteria

The remaining analytic input is isolated in DensityInput. For each given
analytic root family one needs a common change of coordinates, density
identification, ordinary inversion and bounds on derivatives on some smaller
rectangle. The input contains no metric error bounds and no divergence or
testing estimates.
-/

noncomputable section
namespace Calibration.AngularLower

open MeasureTheory Set Directions Targets Support Cancellation Minimax Rates Testing Upper

variable {Θ Ω E T : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k n : ℕ}

/-- Concrete hypotheses to instantiate for the positive-definite submodel.
The source count is k+1 and the ambient dictionary dimension is n. -/
structure DensityInput (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (law : Θ → Measure Ω) (D : Θ → Fin (k+1) → Vec n) (hn : 2 ≤ n) (g : ℝ)
    (x : ℝ → Fin (k+1) → ℝ) (S H : ℝ) where
  e : Ω ≃ᵐ E
  p : ℝ
  hp : 0 < p
  hp' : p < 1
  u : E → ℝ
  v : E → ℝ
  r : E → ℝ
  W : E → E → ℝ
  f : ℝ → ℝ → E → ℝ
  A : ℝ
  B : ℝ
  d : ℕ
  hA : 0 ≤ A
  hB : 0 < B
  U : Set ℝ
  hopen : IsOpen U
  hsub : Icc 0 S ⊆ U
  hinv : ∀ z b, b ∈ Icc 0 H → ∀ s ∈ Icc 0 S,
    f s b z = ∫ t, W z t * angularCF (x b) p g u v r t s
  hmeas : ∀ z b, b ∈ Icc 0 H → ∀ j ≤ k, ∀ s ∈ U, AEStronglyMeasurable
    (fun t => W z t * iteratedDeriv j (angularCF (x b) p g u v r t) s) volume
  henv : ∀ z b, b ∈ Icc 0 H → ∀ j ≤ k, ∃ bound : E → ℝ, Integrable bound ∧
    ∀ t s, s ∈ U →
      ‖W z t * iteratedDeriv j (angularCF (x b) p g u v r t) s‖ ≤ bound t
  hdens : ∀ s ∈ Ioc 0 S, ∀ b ∈ Icc 0 H, Measurable (f s b)
  hsmooth : ∀ z b, b ∈ Icc 0 H →
    ContDiffOn ℝ (k + 1) (fun q => f q b z) (Icc 0 S)
  hdiff : ∀ z s, s ∈ Icc 0 S → ∀ b ∈ Icc 0 H, DifferentiableAt ℝ
    (fun w => iteratedDerivWithin (k+1) (fun q => f q w z) (Icc 0 S) s) b
  hbound : ∀ z s, s ∈ Icc 0 S → ∀ b ∈ Icc 0 H,
    ‖deriv (fun w => iteratedDerivWithin (k+1) (fun q => f q w z) (Icc 0 S) s) b‖ ≤
      A * (1 + ‖z‖ ^ d) * Real.exp (-2 * ‖z‖ ^ 2 / 5)
  hfloor : ∀ s ∈ Ioc 0 S, ∀ b ∈ Icc 0 H, ∀ z,
    B * Real.exp (-2 * ‖z‖ ^ 2 / 3) ≤ f s b z
  model : ∀ s ∈ Ioc 0 S, ∀ w ∈ Icc 0 H, ∃ i,
    D i = Angles.path hn g s (x w) ∧
    (law i).map e = volume.withDensity (fun z => ENNReal.ofReal (f s w z))

/-- Only a smaller positive rectangle of analytic control is needed. -/
def Regular (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (law : Θ → Measure Ω) (D : Θ → Fin (k+1) → Vec n) (hn : 2 ≤ n)
    (g : ℝ) (h : Fin (k+1) → ℝ) : Prop :=
  ∀ (x : ℝ → Fin (k+1) → ℝ) (S H : ℝ), x 0 = h → 0 < S → 0 < H →
    (∀ w : ℝ, |w| ≤ H → (∀ i, AnalyticAt ℝ (fun b => x b i) w) ∧
      rootPoly (x w) = rootPoly (x 0) + Polynomial.C w) →
    ∃ S' H' : ℝ, 0 < S' ∧ S' ≤ S ∧ 0 < H' ∧ H' ≤ H ∧
      Nonempty (DensityInput E law D hn g x S' H')

variable [MetricSpace T] (law : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (law θ)]
    (D : Θ → Fin (k+1) → Vec n) (target : Θ → T)

/-- Covers the four targets, including isometric maps into their ranges. -/
def Four : Prop :=
  ∀ i j, dist (target i) (target j) ∈
    ({dist (factorMultiset (D i)) (factorMultiset (D j)),
      dist (rayMultiset (D i)) (rayMultiset (D j)),
      dist (factorSet (D i)) (factorSet (D j)),
      dist (raySet (D i)) (raySet (D j))} : Set ℝ)

/-- Build the required single-observation alternatives. There is no
assumption about branch geometry, Pearson divergence or sample size. -/
theorem alternatives (hm : 2 ≤ k+1) (hn : 2 ≤ n) {g : ℝ}
    (hg : 0 < g) (h : Fin (k+1) → ℝ) (hinj : Function.Injective h)
    (hmetric : Four D target) (hreg : Regular E law D hn g h) :
    ∃ a c K S H : ℝ, 0 < a ∧ 0 < c ∧ 0 < K ∧ 0 < S ∧ 0 < H ∧
      Alternatives law target (fun i => factorGap hm (D i)) (k+1) a c K S H := by
  obtain ⟨x, S, H, a, A, c, C, hx, hS, hH, ha, _, hc, _, hu⟩ :=
    Branches.angular_family hm hn hg h hinj
  obtain ⟨S', H', hS', hSle, hH', hHle, ⟨M⟩⟩ :=
    hreg x S H hx hS hH (fun w hw => ⟨(hu w hw).1, (hu w hw).2.1⟩)
  have hgeom (w : ℝ) (hw : |w| ≤ H') (s : ℝ) (hs : s ∈ Ioc 0 S') :=
    (hu w (hw.trans hHle)).2.2.2 s ⟨hs.1, hs.2.trans hSle⟩
  have hpath := Branches.realize hm hn hH' x hgeom D target
    (fun i => (law i).map M.e)
    (fun s w => volume.withDensity (fun z => ENNReal.ofReal (M.f s w z)))
    M.model hmetric
  obtain ⟨K, hK, hAlt⟩ := Information.alternatives_from_inversion
    law target (fun i => factorGap hm (D i)) M.e hS' M.hp M.hp' M.hA M.hB
    M.hopen M.hsub M.u M.v M.r x
    (fun w hw => (hu w (by rw [abs_of_pos hw.1]; exact hw.2.trans hHle)).2.1)
    M.W M.f M.hinv M.hmeas M.henv M.hdens M.hsmooth M.hdiff M.hbound M.hfloor hpath
  exact ⟨a, c, K, S', H', ha, hc, hK, hS', hH', hAlt⟩

variable [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [Nonempty Θ]
    [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- Conditional statistical conclusion for any of the four targets, with
constants and cutoffs simultaneous in sample size and separation. The
inputs are the feature inverse and the ordinary density model regularity
specified above. -/
theorem rates {J : Type*} [Fintype J] [Nonempty J]
    (hm : 2 ≤ k+1) (hn : 2 ≤ n) {g α C : ℝ}
    (hg : 0 < g) (h : Fin (k+1) → ℝ) (hinj : Function.Injective h)
    (hmetric : Four D target) (hreg : Regular E law D hn g h)
    (u : J → Ω → ℝ) (hu : ∀ j, Measurable (u j))
    (hα : 0 < α) (hh : α < 1/2) (hC : 0 < C)
    (hb : Continuous (population law (cosine u))) (hT : Continuous target)
    (hinv : Inverse (population law (cosine u)) target (fun i => factorGap hm (D i)) (k+1) C) :
    let gap := fun i => factorGap hm (D i)
    ∃ (Δ₀ : ℝ) (N₀ : ℕ) (l₁ l₂ U₁ U₂ : ℝ), 0 < Δ₀ ∧ 0 < N₀ ∧
      0 < l₁ ∧ 0 < l₂ ∧ 0 < U₁ ∧ 0 < U₂ ∧
      ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ Δ₀ → ∀ N : ℕ, N₀ ≤ N →
        let sample := fun θ : Restricted gap Δ => Measure.pi (fun _ : Fin N => law θ.val)
        let t := fun θ : Restricted gap Δ => target θ.val
        Nonempty (Restricted gap Δ) ∧
        pointMinimax sample t ∈ Icc (l₁ * rate (k+1) N Δ) (U₁ * rate (k+1) N Δ) ∧
        diameterMinimax sample t α ∈ Icc (l₂ * rate (k+1) N Δ) (U₂ * rate (k+1) N Δ) := by
  obtain ⟨a,c,K,S,H,ha,hc,hK,hS,hH,hAlt⟩ :=
    alternatives law D target hm hn hg h hinj hmetric hreg
  exact Minimax.sharp_rates law target _ u hu (Nat.succ_pos k) hα hh
    ha hc hC hK hS hH hb hT hinv hAlt


section Witness

open Filter
open scoped Topology

/-- Analyticity is more than is necessary for uniqueness. Any two continuous
factorizations passing through a simple list agree as labelled lists near zero. -/
theorem local_uniqueness {x y : ℝ → Fin (k+1) → ℝ} {h : Fin (k+1) → ℝ}
    (hinj : Function.Injective h) (hx : x 0 = h) (hy : y 0 = h)
    (hxc : ∀ i, ContinuousAt (fun w => x w i) 0)
    (hyc : ∀ i, ContinuousAt (fun w => y w i) 0)
    (he : ∀ᶠ w in 𝓝 (0 : ℝ), rootPoly (x w) = rootPoly h + Polynomial.C w ∧
      rootPoly (y w) = rootPoly h + Polynomial.C w) :
    x =ᶠ[𝓝 (0 : ℝ)] y := by
  have coord (i : Fin (k+1)) : ∀ᶠ w in 𝓝 (0 : ℝ), x w i = y w i := by
    let f := fun t => -(rootPoly h).eval t
    have hf : HasStrictDerivAt f (-(Polynomial.derivative (rootPoly h)).eval (h i)) (h i) :=
      ((rootPoly h).hasStrictDerivAt (h i)).neg
    have hf' := hf.hasStrictFDerivAt_equiv (neg_ne_zero.mpr (Roots.simple h hinj i))
    have hxt : Tendsto (fun w => x w i) (𝓝 0) (𝓝 (h i)) := by
      simpa only [ContinuousAt, hx] using hxc i
    have hyt : Tendsto (fun w => y w i) (𝓝 0) (𝓝 (h i)) := by
      simpa only [ContinuousAt, hy] using hyc i
    filter_upwards [he, hxt.eventually hf'.eventually_left_inverse,
      hyt.eventually hf'.eventually_left_inverse] with w hw hwx hwy
    have val (z : Fin (k+1) → ℝ) (hz : rootPoly z = rootPoly h + Polynomial.C w) :
        f (z i) = w := by
      have h0 := Roots.at_root z i
      rw [hz, Polynomial.eval_add, Polynomial.eval_C] at h0
      exact neg_eq_iff_add_eq_zero.mpr h0
    rw [val _ hw.1] at hwx
    rw [val _ hw.2] at hwy
    exact hwx.symm.trans hwy
  exact (eventually_all.mpr coord).mono fun _ hw => funext hw

omit [∀ θ, IsProbabilityMeasure (law θ)] [Nonempty Θ] [TopologicalSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] in
/-- For each admissible simple list, the antecedent in Regular is realized
on a nontrivial interval. In particular Regular entails an actual local
density model at arbitrarily small positive scales. This implication
does not construct the remaining model-specific analytic bounds. -/
theorem regular_has_witness (hm : 2 ≤ k+1) (hn : 2 ≤ n) {g : ℝ}
    (hg : 0 < g) (h : Fin (k+1) → ℝ) (hinj : Function.Injective h)
    (hreg : Regular E law D hn g h) {S₀ H₀ : ℝ} (hS₀ : 0 < S₀) (hH₀ : 0 < H₀) :
    ∃ (x : ℝ → Fin (k+1) → ℝ) (S H : ℝ),
      x 0 = h ∧ 0 < S ∧ S ≤ S₀ ∧ 0 < H ∧ H ≤ H₀ ∧
      (∀ w : ℝ, |w| ≤ H → (∀ i, AnalyticAt ℝ (fun b => x b i) w) ∧
        rootPoly (x w) = rootPoly (x 0) + Polynomial.C w) ∧
      Nonempty (DensityInput E law D hn g x S H) := by
  obtain ⟨x, S, H, _, _, _, _, hx, hS, hH, _, _, _, _, hu⟩ :=
    Branches.angular_family hm hn hg h hinj
  obtain ⟨S', H', hS', hSle, hH', hHle, M⟩ :=
    hreg x (min S S₀) (min H H₀) hx (by positivity) (by positivity) (fun w hw =>
      ⟨(hu w (hw.trans (min_le_left _ _))).1, (hu w (hw.trans (min_le_left _ _))).2.1⟩)
  refine ⟨x, S', H', hx, hS', hSle.trans (min_le_right _ _), hH',
    hHle.trans (min_le_right _ _), ?_, M⟩
  intro w hw
  have hw' := hw.trans (hHle.trans (min_le_left _ _))
  exact ⟨(hu w hw').1, (hu w hw').2.1⟩

end Witness

end Calibration.AngularLower
