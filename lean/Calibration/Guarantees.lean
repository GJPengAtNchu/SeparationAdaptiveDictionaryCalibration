import Calibration.AngularLower
import Calibration.Direct
import Calibration.Support

/-!
# Direct-bank guarantees for all four targets

The experiment assumes the scalar Gaussian mixture at each measured
projection. We use the attainable target space with its relative metric.
The same bank and unrestricted decisions are used at every separation.
-/

noncomputable section
namespace Calibration.Guarantees

open MeasureTheory Directions Direct Upper Rates Testing Targets Support
open scoped NNReal

/-- The directional form of the experiment in Sections 2 and 3. -/
structure Experiment (Θ : Type*) [TopologicalSpace Θ] (m n : ℕ) where
  hm : 2 ≤ m
  hn : 2 ≤ n
  g : ℝ
  G : ℝ
  Λ : ℝ
  c : ℝ
  hg : 0 < g
  hc : 0 < c
  t : Row m n → ℝ
  distinct : Function.Injective t
  D : Θ → Fin m → Vec n
  p : Θ → ℝ
  d : Θ → Row m n → ℝ≥0
  law : Θ → Measure (Vec n)
  probability : ∀ θ, IsProbabilityMeasure (law θ)
  gains : ∀ θ i, ‖D θ i‖ ∈ Set.Icc g G
  activation : ∀ θ, p θ ∈ Set.Ioo (0:ℝ) 1
  noise : ∀ θ r, (d θ r : ℝ) ≤ Λ
  dictionary_continuous : Continuous D
  activation_continuous : Continuous p
  noise_continuous : ∀ r, Continuous (fun θ => (d θ r : ℝ))
  marginals : Projected law t D p d

variable {Θ Y : Type*} [TopologicalSpace Θ] {m n : ℕ} (M : Experiment Θ m n)

def gap [NeZero m] (θ : Θ) := factorGap M.hm (M.D θ)
def features := bank M.law M.c M.t
def observations (N : ℕ) (θ : Θ) := Measure.pi (fun _ : Fin N => M.law θ)
def estimateFeatures (N : ℕ) := empirical (N := N) (cosine (phase M.c M.t))

theorem features_continuous : Continuous (features M) :=
  bank_continuous M.marginals M.activation M.hc.le
    (fun i => (continuous_apply i).comp M.dictionary_continuous)
    M.activation_continuous M.noise_continuous

variable [MetricSpace Y] [NeZero m]

/-- Explicit simultaneous upper conclusions, with constants independent of
N and the separation threshold. The estimator and region use only the bank
means. The two infima use decisions on the full sample. -/
def Holds (T : Θ → Y) : Prop :=
  letI : MeasurableSpace (Set.range T) := borel _
  let target := inRange T
  let j := Fintype.card (Index m n)
  ∃ C : ℝ, 0 < C ∧ Inverse (features M) target (gap M) m C ∧
    ∀ α : ℝ, 0 < α → α < 1 → ∀ N : ℕ, 0 < N →
      let h := radius j N α
      let law := observations M N
      let z := estimateFeatures M N
      let R := fun ω => region (features M) target h (z ω)
      (∃ est : (Index m n → ℝ) → Set.range T,
        Measurable est ∧ Honest law target α R ∧
        (∀ U : Set (Set.range T), IsOpen U → MeasurableSet {ω | (R ω ∩ U).Nonempty}) ∧
        (∀ ω, Metric.diam (R ω) ≤ min (Metric.diam (Set.range target)) (C * (2*h)^(1/(m:ℝ)))) ∧
        ∀ θ,
          (∫ ω, dist (est (z ω)) (target θ) ∂law θ) ≤ pointConstant j C * rate m N (gap M θ) ∧
          (∫ ω, Metric.diam (R ω) ∂law θ) ≤ diameterConstant j C α * rate m N (gap M θ)) ∧
      ∀ Δ : ℝ, Nonempty {θ : Θ // Δ ≤ gap M θ} →
        let sub := @Subtype.val Θ (fun θ => Δ ≤ gap M θ)
        pointMinimax (law ∘ sub) (target ∘ sub) ≤ pointConstant j C * rate m N Δ ∧
        diameterMinimax (law ∘ sub) (target ∘ sub) α ≤ diameterConstant j C α * rate m N Δ

variable [Nonempty Θ] [CompactSpace Θ]

omit [NeZero m] in
/-- The shared activation probability is uniformly Lipschitz in the bank means. -/
theorem probability_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ u, |M.p θ - M.p u| ≤ C * dist (features M θ) (features M u) :=
  Direct.activation (isCompact_range M.activation_continuous) (Set.range_nonempty M.p)
    (Set.range_subset_iff.mpr M.activation) (by have := M.hm; omega) (by have := M.hn; omega)
    M.hg M.hc M.distinct M.gains (fun _ => Set.mem_range_self _) M.noise M.marginals

variable [MeasurableSpace Θ] [BorelSpace Θ]

set_option maxHeartbeats 1000000 in
theorem for_target {T : Θ → Y} {L : ℝ} (hT : Continuous T) (hL : 0 ≤ L)
    (hlift : ∀ θ u (π : Equiv.Perm (Fin m)) (R : ℝ),
      (∀ j, dist (factor (M.D θ j)) (factor (M.D u (π j))) ≤ R) →
        dist (T θ) (T u) ≤ L * R) :
    Holds M T := by
  letI : MeasurableSpace (Set.range T) := borel _
  letI : BorelSpace (Set.range T) := ⟨rfl⟩
  letI : ∀ θ, IsProbabilityMeasure (M.law θ) := M.probability
  letI : Nonempty (Index m n) := index_nonempty m n
  have hm : 0 < m := by have := M.hm; omega
  have hn : 0 < n := by have := M.hn; omega
  have h := Direct.inverse (T := inRange T) (gap := gap M)
    (isCompact_range M.activation_continuous) (Set.range_nonempty M.p)
    (Set.range_subset_iff.mpr M.activation) hm hn M.hg M.hc M.distinct M.gains
    (fun _ => Set.mem_range_self _) M.noise M.marginals hL
    (fun θ u π R hπ => hlift θ u π R hπ)
    (fun θ _ _ hne => gap_le M.hm (M.D θ) hne)
  obtain ⟨C,hC,hi⟩ := h
  refine ⟨C,hC,hi,?_⟩
  intro α ha ha' N hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hT' := continuous_inRange T hT
  have hb := features_continuous M
  have hu := phase_measurable M.c M.t
  constructor
  · have had := cosine_adaptive M.law _ hu hm hN' hC.le ha ha' hb hT' hi
    exact had
  · intro Δ hne
    letI : Nonempty {θ : Θ // Δ ≤ gap M θ} := hne
    have hmux := cosine_upper M.law _ hu (@Subtype.val Θ (fun θ => Δ ≤ gap M θ))
      (fun θ => θ.property) hm hN' hC.le ha ha' hb hT' hi
    exact hmux

/-- Theorem 1(i,ii), Theorem 2(i,ii) and the upper bounds in (iii)
for both multisets and both supports, under the directional model.
All collision-uniform rates follow by taking Δ = 0 in `Holds`. -/
theorem all_four :
    Holds M (fun θ => factorMultiset (M.D θ)) ∧
    Holds M (fun θ => rayMultiset (M.D θ)) ∧
    Holds M (fun θ => factorSet (M.D θ)) ∧
    Holds M (fun θ => raySet (M.D θ)) := by
  have hg : ∀ θ j, M.g ≤ ‖M.D θ j‖ := fun θ j => (M.gains θ j).1
  have hn := fun θ j => M.hg.trans_le (hg θ j)
  have hL : 0 ≤ (Real.sqrt 2)⁻¹ * (2/M.g^2) := by positivity
  exact ⟨for_target M (factor_multiset_continuous M.dictionary_continuous)
      zero_le_one (Targets.factor_lift M.D),
    for_target M (ray_multiset_continuous M.dictionary_continuous hn)
      hL (Targets.ray_lift M.hg M.D hg),
    for_target M (factor_set_continuous M.dictionary_continuous)
      zero_le_one (Support.factor_lift M.D),
    for_target M (ray_set_continuous M.dictionary_continuous hn)
      hL (Support.ray_lift M.hg M.D hg)⟩


/-- The bank means identify the dictionary up to signs and permutations,
as well as the common activation probability, including at collisions. -/
theorem feature_identification {θ u : Θ} (he : features M θ = features M u) :
    M.p θ = M.p u ∧ ∃ π : Equiv.Perm (Fin m),
      ∀ i, M.D θ i = M.D u (π i) ∨ M.D θ i = -M.D u (π i) := by
  obtain ⟨_, _, hp⟩ := probability_bound M
  have hp' := hp θ u
  rw [he, dist_self, mul_zero] at hp'
  refine ⟨sub_eq_zero.mp (abs_nonpos_iff.mp hp'), ?_⟩
  obtain ⟨_,_,hi,_⟩ := (all_four M).1
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by have := M.hm; omega)
  have hh := hi.holder θ u
  rw [he, dist_self, Real.zero_rpow (by positivity : 1/(m : ℝ) ≠ 0), mul_zero] at hh
  have hfac : factorMultiset (M.D θ) = factorMultiset (M.D u) :=
    dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  exact (factor_multiset_eq_iff M.hg (fun i => (M.gains θ i).1)
    (fun i => (M.gains u i).1)).mp hfac

theorem law_identification {θ u : Θ} (he : M.law θ = M.law u) :
    M.p θ = M.p u ∧ ∃ π : Equiv.Perm (Fin m),
      ∀ i, M.D θ i = M.D u (π i) ∨ M.D θ i = -M.D u (π i) := by
  apply feature_identification M
  funext i
  unfold features bank population
  rw [he]

/-- Both minimax criteria on every sufficiently small separation class.
Setting Δ = 0 gives the unrestricted case. -/
def Sharp (T : Θ → Y) (α : ℝ) : Prop :=
  letI : MeasurableSpace (Set.range T) := borel _
  ∃ (Δ₀ : ℝ) (N₀ : ℕ) (l₁ l₂ U₁ U₂ : ℝ), 0 < Δ₀ ∧ 0 < N₀ ∧
      0 < l₁ ∧ 0 < l₂ ∧ 0 < U₁ ∧ 0 < U₂ ∧
      ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ Δ₀ → ∀ N : ℕ, N₀ ≤ N →
        let law := fun θ : Minimax.Restricted (gap M) Δ => observations M N θ.val
        let target := fun θ : Minimax.Restricted (gap M) Δ => inRange T θ.val
        Nonempty (Minimax.Restricted (gap M) Δ) ∧
        pointMinimax law target ∈ Set.Icc (l₁ * rate m N Δ) (U₁ * rate m N Δ) ∧
        diameterMinimax law target α ∈ Set.Icc (l₂ * rate m N Δ) (U₂ * rate m N Δ)

/-- Both comparison thresholds and the point constants are uniform in α. -/
def UniformSharp (T : Θ → Y) : Prop :=
  letI : MeasurableSpace (Set.range T) := borel _
  Minimax.UniformRates M.law (inRange T) (gap M) m

set_option maxHeartbeats 1200000 in
theorem uniform_for_target {T : Θ → Y} (hT : Continuous T) (hU : Holds M T)
    (hpath : ∃ a c K S H : ℝ, 0 < a ∧ 0 < c ∧ 0 < K ∧ 0 < S ∧ 0 < H ∧
      Minimax.Alternatives M.law (inRange T) (gap M) m a c K S H) :
    UniformSharp M T := by
  letI : MeasurableSpace (Set.range T) := borel _
  letI : BorelSpace (Set.range T) := ⟨rfl⟩
  letI : CompactSpace (Set.range T) := compact_range T hT
  letI : ∀ θ, IsProbabilityMeasure (M.law θ) := M.probability
  letI : Nonempty (Index m n) := index_nonempty m n
  have hm : 0 < m := by have := M.hm; omega
  obtain ⟨C,hC,hi,_⟩ := hU
  obtain ⟨a,c,K,S,H,ha,hc,hK,hs,he,hp⟩ := hpath
  have res := Minimax.sharp_rates_uniform M.law (inRange T) (gap M) _ (phase_measurable M.c M.t)
    hm ha hc hC hK hs he (features_continuous M) (continuous_inRange T hT) hi hp
  exact res

variable {α : ℝ}

omit [Nonempty Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] in
/-- Specializing preserves the witnesses for the fixed-level API. -/
theorem specialize {T : Θ → Y} (h : UniformSharp M T)
    (hα : 0 < α) (hh : α < 1/2) : Sharp M T α := by
  obtain ⟨d,n,l₁,U₁,hd,hn,hl₁,hU₁,hall⟩ := h
  obtain ⟨l₂,U₂,hl₂,hU₂,hr⟩ := hall α hα hh
  exact ⟨d,n,l₁,l₂,U₁,U₂,hd,hn,hl₁,hl₂,hU₁,hU₂,hr⟩

theorem sharp_for_target {T : Θ → Y} (hT : Continuous T) (hU : Holds M T)
    (hα : 0 < α) (hh : α < 1/2)
    (hpath : ∃ a c K S H : ℝ, 0 < a ∧ 0 < c ∧ 0 < K ∧ 0 < S ∧ 0 < H ∧
      Minimax.Alternatives M.law (inRange T) (gap M) m a c K S H) :
    Sharp M T α := by
  exact specialize M (uniform_for_target M hT hU hpath) hα hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ}

set_option maxHeartbeats 1600000 in
/-- Both sharp minimax rates for all four calibration targets. The only
additional model hypothesis beyond the upper-bound experiment is the
analytic angular submodel in AngularLower.Regular, including its density
identification and envelope conditions. Neither inverse stability nor a
divergence bound is assumed. The dimension is written m = k + 1. -/
theorem uniform_all_four (M' : Experiment Θ (k+1) n)
    {g : ℝ} (hg : 0 < g)
    (h : Fin (k+1) → ℝ) (hinj : Function.Injective h)
    (hreg : AngularLower.Regular E M'.law M'.D M'.hn g h) :
    UniformSharp M' (fun θ => factorMultiset (M'.D θ)) ∧
    UniformSharp M' (fun θ => rayMultiset (M'.D θ)) ∧
    UniformSharp M' (fun θ => factorSet (M'.D θ)) ∧
    UniformSharp M' (fun θ => raySet (M'.D θ)) := by
  letI : ∀ θ, IsProbabilityMeasure (M'.law θ) := M'.probability
  have hn := fun θ j => M'.hg.trans_le (M'.gains θ j).1
  obtain ⟨hf, hr, hfs, hrs⟩ := all_four M'
  refine ⟨uniform_for_target M' (factor_multiset_continuous M'.dictionary_continuous)
      hf ?_,
    uniform_for_target M' (ray_multiset_continuous M'.dictionary_continuous hn)
      hr ?_,
    uniform_for_target M' (factor_set_continuous M'.dictionary_continuous)
      hfs ?_,
    uniform_for_target M' (ray_set_continuous M'.dictionary_continuous hn)
      hrs ?_⟩
  all_goals
    refine AngularLower.alternatives M'.law M'.D _ M'.hm M'.hn hg h hinj ?_ hreg
    intro i j
    simp [inRange_dist]

theorem sharp_all_four (M' : Experiment Θ (k+1) n)
    (hα : 0 < α) (hh : α < 1/2) {g : ℝ} (hg : 0 < g)
    (h : Fin (k+1) → ℝ) (hinj : Function.Injective h)
    (hreg : AngularLower.Regular E M'.law M'.D M'.hn g h) :
    Sharp M' (fun θ => factorMultiset (M'.D θ)) α ∧
    Sharp M' (fun θ => rayMultiset (M'.D θ)) α ∧
    Sharp M' (fun θ => factorSet (M'.D θ)) α ∧
    Sharp M' (fun θ => raySet (M'.D θ)) α := by
  obtain ⟨a,b,c,d⟩ := uniform_all_four M' hg h hinj hreg
  exact ⟨specialize M' a hα hh, specialize M' b hα hh,
    specialize M' c hα hh, specialize M' d hα hh⟩

end Calibration.Guarantees
