import Calibration.Paper

/-! Section 4. Nonempty regions and decisions with the smaller target range. -/
noncomputable section
namespace Calibration.Restricted
open MeasureTheory Independent Directions Upper Testing Targets Support Set
open scoped Classical

section Replacement
variable {Ω T Θ : Type*} [MeasurableSpace Ω] [MetricSpace T]

def fill (C : Ω → Set T) (t₀ : T) (w : Ω) := if C w = ∅ then {t₀} else C w

omit [MeasurableSpace Ω] in
theorem fill_spec (C : Ω → Set T) (t₀ : T) (w : Ω) :
    (fill C t₀ w).Nonempty ∧ C w ⊆ fill C t₀ w ∧
    Metric.diam (fill C t₀ w) = Metric.diam (C w) := by
  unfold fill
  split
  · rename_i h; simp [h]
  · rename_i h; exact ⟨Set.nonempty_iff_ne_empty.mpr h,Set.Subset.rfl,rfl⟩

theorem replace (law : Θ → Measure Ω) [∀ θ, IsProbabilityMeasure (law θ)]
    (target : Θ → T) {α : ℝ} (C : Ω → Set T) (t₀ : T)
    (h : Honest law target α C)
    (hit : ∀ U : Set T, IsOpen U → MeasurableSet {w | (C w ∩ U).Nonempty}) :
    Honest law target α (fill C t₀) ∧
    (∀ U : Set T, IsOpen U → MeasurableSet {w | (fill C t₀ w ∩ U).Nonempty}) ∧
    ∀ w, (fill C t₀ w).Nonempty ∧ Metric.diam (fill C t₀ w) = Metric.diam (C w) := by
  have hm : MeasurableSet {w | C w = ∅} := by
    simpa [Set.nonempty_iff_ne_empty,Set.compl_setOf] using (hit univ isOpen_univ).compl
  have test (p : Set T → Prop) (hp : MeasurableSet {w | p (C w)}) :
      MeasurableSet {w | p (fill C t₀ w)} := by
    have he : {w | p (fill C t₀ w)} =
        ({w | C w = ∅} ∩ {w | p {t₀}}) ∪ ({w | C w = ∅}ᶜ ∩ {w | p (C w)}) := by
      ext w; by_cases hw : C w = ∅ <;> simp [fill,hw]
    rw [he]
    exact (hm.inter (MeasurableSet.const _)).union (hm.compl.inter hp)
  refine ⟨⟨fun t => test (fun s => t ∈ s) (h.1 t),?_,fun θ => ?_⟩,
    fun U hU => test (fun s => (s ∩ U).Nonempty) (hit U hU),
    fun w => ⟨(fill_spec C t₀ w).1,(fill_spec C t₀ w).2.2⟩⟩
  · simp_rw [fun w => (fill_spec C t₀ w).2.2]
    exact h.2.1
  · exact (h.2.2 θ).trans (measureReal_mono fun w hw => (fill_spec C t₀ w).2.1 hw)
end Replacement

variable {Θ Ω : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] {m n : ℕ}
    (M : Model Θ Ω m n)

def restrict (s : Set Θ) : Model s Ω m n where
  hm := M.hm
  hn := M.hn
  g := M.g
  G := M.G
  Λ := M.Λ
  hg := M.hg
  D := M.D ∘ Subtype.val
  p := M.p ∘ Subtype.val
  cov := M.cov ∘ Subtype.val
  gains := fun θ => M.gains θ
  activation := fun θ => M.activation θ
  symmetric := fun θ => M.symmetric θ
  psd := fun θ => M.psd θ
  bounded := fun θ => M.bounded θ
  dictionary_continuous := M.dictionary_continuous.comp continuous_subtype_val
  activation_continuous := M.activation_continuous.comp continuous_subtype_val
  covariance_continuous := M.covariance_continuous.comp continuous_subtype_val
  P := M.P ∘ Subtype.val
  probability := fun θ => M.probability θ
  B := M.B ∘ Subtype.val
  Z := M.Z ∘ Subtype.val
  ε := M.ε ∘ Subtype.val
  mb := fun θ => M.mb θ
  mz := fun θ => M.mz θ
  me := fun θ => M.me θ
  bern := fun θ => M.bern θ
  normal := fun θ => M.normal θ
  independent := fun θ => M.independent θ
  independent_noise := fun θ => M.independent_noise θ
  gaussian := fun θ => M.gaussian θ

omit [TopologicalSpace Θ] in
theorem region_eq {Y E : Type*} [MetricSpace Y] [MetricSpace E]
    (s : Set Θ) (b : Θ → E) (T : Θ → Y) (h : ℝ) (z : E) :
    region (b ∘ @Subtype.val Θ (· ∈ s)) (T ∘ Subtype.val) h z =
      T '' (s ∩ {θ | dist (b θ) z ≤ h}) := by
  ext y
  constructor
  · rintro ⟨⟨x,hx⟩,hh,rfl⟩; exact ⟨x,⟨hx,hh⟩,rfl⟩
  · rintro ⟨x,⟨hx,hh⟩,rfl⟩; exact ⟨⟨x,hx⟩,hh,rfl⟩

/-- Use the known separation threshold in both the net and the feasible set.
The output types in Holds are precisely the four restricted ranges. -/
theorem known [NeZero m] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (Δ : ℝ) (hs : Nonempty {θ : Θ // Δ ≤ Bank.gap M θ}) {c : ℝ} (hc : 0 < c) :
    let R := restrict M {θ | Δ ≤ Bank.gap M θ}
    let t := Paper.nodes m n
    Bank.Holds R c t (fun θ => factorMultiset (R.D θ)) ∧
    Bank.Holds R c t (fun θ => rayMultiset (R.D θ)) ∧
    Bank.Holds R c t (fun θ => factorSet (R.D θ)) ∧
    Bank.Holds R c t (fun θ => raySet (R.D θ)) := by
  let s := {θ | Δ ≤ Bank.gap M θ}
  have he : IsClosed s := isClosed_le continuous_const
    ((continuous_gap M.hm).comp M.dictionary_continuous)
  letI : CompactSpace s := isCompact_iff_compactSpace.mp he.isCompact
  letI : Nonempty s := hs
  exact (Paper.upper (restrict M s) hc).2.2
end Calibration.Restricted
