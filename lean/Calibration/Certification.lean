import Calibration.Upper

/-!
Fixed-sample certification in Section 7.3. The region and the fit may
depend on the same observations. The conclusion bounds the joint event
of issuing a certificate and missing its tolerance.
-/
noncomputable section
open Set MeasureTheory
namespace Calibration.Certification
open Calibration.Upper Calibration.Testing

variable {Θ E Y Ω : Type*} [MetricSpace Y] [MeasurableSpace Ω]

/-- A nonempty compatible region fits inside the closed ball about the estimate. -/
def certifies (R : Set Y) (fit : Y) (τ : ℝ) : Prop :=
  R.Nonempty ∧ ∀ u ∈ R, dist fit u ≤ τ

/-- A worst compatible target exists whenever the compact region is nonempty. -/
theorem attained {R : Set Y} (hc : IsCompact R) (hne : R.Nonempty) (fit : Y) :
    ∃ u ∈ R, ∀ v ∈ R, dist fit v ≤ dist fit u := by
  obtain ⟨u, hu, hmax⟩ := hc.exists_isMaxOn hne
    (continuous_const.dist continuous_id : Continuous (fun v => dist fit v)).continuousOn
  exact ⟨u, hu, fun _ hv => hmax hv⟩

/-- A false certificate entails noncoverage. The same argument works for any
more conservative decision, for example one based on an upper bound. -/
theorem false_certificate {law : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (law θ)]
    {T : Θ → Y} {R : Ω → Set Y} {α τ : ℝ}
    (h : Honest law T α R) (fit : Ω → Y) (issue : Set Ω)
    (hsafe : ∀ w ∈ issue, certifies (R w) (fit w) τ) (θ : Θ) :
    (law θ).real {w | w ∈ issue ∧ τ < dist (fit w) (T θ)} ≤ α := by
  have hs : {w | w ∈ issue ∧ τ < dist (fit w) (T θ)} ⊆
      {w | T θ ∈ R w}ᶜ := by
    intro w hw hmem
    exact (not_lt_of_ge ((hsafe w hw.1).2 _ hmem)) hw.2
  refine (measureReal_mono hs).trans ?_
  rw [measureReal_compl (h.1 (T θ)), measureReal_univ_eq_one]
  linarith [h.2.2 θ]

variable [MetricSpace E] [TopologicalSpace Θ] [CompactSpace Θ]
    {b : Θ → E} {T : Θ → Y}

/-- Closed witness sets in the product of feature space and target space. -/
private theorem closed_witness (hb : Continuous b) (ht : Continuous T)
    (r : ℝ) {F : Set ℝ} (hf : IsClosed F) :
    IsClosed {p : E × Y | ∃ u ∈ region b T r p.1, dist p.2 u ∈ F} := by
  let S : Set ((E × Y) × Θ) :=
    {p | dist (b p.2) p.1.1 ≤ r} ∩ {p | dist p.1.2 (T p.2) ∈ F}
  have hc : IsClosed S :=
    (isClosed_le ((hb.comp continuous_snd).dist (continuous_fst.comp continuous_fst))
      continuous_const).inter
      (hf.preimage ((continuous_snd.comp continuous_fst).dist (ht.comp continuous_snd)))
  have he : {p : E × Y | ∃ u ∈ region b T r p.1, dist p.2 u ∈ F} = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨_, ⟨θ, hθ, rfl⟩, hd⟩
      exact ⟨(p, θ), ⟨hθ, hd⟩, rfl⟩
    · rintro ⟨⟨q, θ⟩, ⟨hθ, hd⟩, rfl⟩
      exact ⟨T θ, ⟨θ, hθ, rfl⟩, hd⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hc

variable [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

/-- The exact decision is measurable even for a data-dependent center. -/
theorem measurable_certificate (hb : Continuous b) (ht : Continuous T) (r τ : ℝ)
    {z : Ω → E} {fit : Ω → Y} (hz : Measurable z) (ha : Measurable fit) :
    MeasurableSet {w | certifies (region b T r (z w)) (fit w) τ} := by
  obtain ⟨F, hF, _, he, _⟩ := (isOpen_Ioi (a := τ)).exists_iUnion_isClosed
  let wits (A : Set ℝ) := {p : E × Y | ∃ u ∈ region b T r p.1, dist p.2 u ∈ A}
  have heq : {p : E × Y | certifies (region b T r p.1) p.2 τ} =
      wits univ ∩ (⋃ i, wits (F i))ᶜ := by
    have hu : wits (Ioi τ) = ⋃ i, wits (F i) := by
      rw [← he]
      ext p
      simp only [wits, mem_setOf_eq, mem_iUnion]
      exact ⟨fun ⟨u, hu, i, hi⟩ => ⟨i, u, hu, hi⟩, fun ⟨i, u, hu, hi⟩ => ⟨u, hu, i, hi⟩⟩
    rw [← hu]
    ext p
    simp [wits, certifies, Set.Nonempty]
  have hm : MeasurableSet {p : E × Y | certifies (region b T r p.1) p.2 τ} := by
    rw [heq]
    exact (closed_witness hb ht r isClosed_univ).measurableSet.inter
      (MeasurableSet.iUnion fun i => (closed_witness hb ht r (hF i)).measurableSet).compl
  exact hm.preimage (hz.prodMk ha)

/-- Fixed-N joint risk, with the Borel event proved in the same statement. -/
theorem fixed_sample (hb : Continuous b) (ht : Continuous T) (r τ : ℝ)
    {z : Ω → E} {fit : Ω → Y} (hz : Measurable z) (ha : Measurable fit)
    {law : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (law θ)] {α : ℝ}
    (h : Honest law T α (fun w => region b T r (z w))) (θ : Θ) :
    let bad := {w | certifies (region b T r (z w)) (fit w) τ ∧ τ < dist (fit w) (T θ)}
    MeasurableSet bad ∧ (law θ).real bad ≤ α := by
  exact ⟨(measurable_certificate hb ht r τ hz ha).inter
      (measurableSet_lt measurable_const (ha.dist measurable_const)),
    false_certificate h fit {w | certifies (region b T r (z w)) (fit w) τ}
      (fun _ hw => hw) θ⟩

end Calibration.Certification
