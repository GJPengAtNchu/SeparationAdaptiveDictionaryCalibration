import Calibration.Full

/-!
# The zero threshold and the original parameter space

A surjective change of parameter index preserves the point and diameter
minimax risks, including the class of honest confidence regions. Applying
this to the zero factor-gap threshold gives Theorem 2.1(iii) and
Corollary 5.1 directly on the original family.
-/
noncomputable section
namespace Calibration.Unrestricted
open MeasureTheory Testing Independent Directions Support Targets Rates
variable {Θ Ω Y I : Type*} [MeasurableSpace Ω] [MetricSpace Y]

section Index

variable (law : Θ → Measure Ω) (T : Θ → Y) {u : I → Θ}

theorem point_reindex [MeasurableSpace Y] (hu : Function.Surjective u) :
    pointMinimax (law ∘ u) (T ∘ u) = pointMinimax law T := by
  unfold pointMinimax
  exact iInf_congr fun est => hu.iSup_comp
    (fun θ => ∫ w, dist (est.val w) (T θ) ∂law θ)

theorem honest_reindex (α : ℝ) (hu : Function.Surjective u) :
    Honest (law ∘ u) (T ∘ u) α = Honest law T α := by
  funext C
  apply propext
  exact ⟨fun ⟨hm,hd,h⟩ => ⟨hm,hd,fun θ => by obtain ⟨i,rfl⟩ := hu θ; exact h i⟩,
    fun ⟨hm,hd,h⟩ => ⟨hm,hd,fun i => h (u i)⟩⟩

theorem diameter_reindex (α : ℝ) (hu : Function.Surjective u) :
    diameterMinimax (law ∘ u) (T ∘ u) α = diameterMinimax law T α := by
  unfold diameterMinimax
  rw [honest_reindex law T α hu]
  exact iInf_congr fun D => hu.iSup_comp
    (fun θ => ∫ w, Metric.diam (D.val w) ∂law θ)

end Index

variable [TopologicalSpace Θ] {k n : ℕ} (M : Model Θ Ω (k+1) n) (T : Θ → Y)

theorem onto :
    Function.Surjective (@Subtype.val Θ (fun θ => 0 ≤ factorGap M.hm (M.D θ))) :=
  fun θ => ⟨⟨θ,gap_nonneg M.hm _⟩,rfl⟩

def sample (N : ℕ) (θ : Θ) := Measure.pi (fun _ : Fin N => M.law θ)

def PointUpper : Prop :=
  letI : MeasurableSpace (Set.range T) := borel _
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
    pointMinimax (sample M N) (inRange T) ≤ C * (N : ℝ)^(-(1 / (2 * ((k+1 : ℕ) : ℝ))))

def Sharp (α : ℝ) : Prop :=
  letI : MeasurableSpace (Set.range T) := borel _
  ∃ (N₀ : ℕ) (a b A B : ℝ), 0 < N₀ ∧ 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < B ∧
    ∀ N ≥ N₀, let r := (N : ℝ)^(-(1 / (2 * ((k+1 : ℕ) : ℝ))))
      pointMinimax (sample M N) (inRange T) ∈ Set.Icc (a*r) (A*r) ∧
      diameterMinimax (sample M N) (inRange T) α ∈ Set.Icc (b*r) (B*r)

private theorem at_zero (k : ℕ) {N : ℕ} (hn : 0 < N) :
    rate (k+1) N 0 = (N : ℝ)^(-(1 / (2 * ((k+1 : ℕ) : ℝ)))) := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  rw [rate_collision (Nat.succ_pos k) hn' (edge_pos _ hn').le, edge_eq _ hn']

theorem of_rates {α : ℝ} (h : Paper.RatesAndSizes M T α) : Sharp M T α := by
  letI : MeasurableSpace (Set.range T) := borel _
  obtain ⟨D,N₀,a,b,A,B,hD,hN,ha,hb,hA,hB,hall⟩ := h.1
  refine ⟨N₀,a,b,A,B,hN,ha,hb,hA,hB,?_⟩
  intro N hn
  let u := @Subtype.val Θ (fun θ => 0 ≤ factorGap M.hm (M.D θ))
  have H : pointMinimax (sample M N ∘ u) (inRange T ∘ u) ∈
      Set.Icc (a*rate (k+1) N 0) (A*rate (k+1) N 0) ∧
    diameterMinimax (sample M N ∘ u) (inRange T ∘ u) α ∈
      Set.Icc (b*rate (k+1) N 0) (B*rate (k+1) N 0) := (hall 0 le_rfl hD.le N hn).2
  rw [point_reindex _ _ (onto M), diameter_reindex _ _ _ (onto M),
      at_zero k (hN.trans_le hn)] at H
  exact H

variable [Nonempty Θ]

theorem of_bank {c : ℝ} {t : Fin (Bank.count (k+1) n) → ℝ}
    (h : Bank.Holds M c t T) : PointUpper M T := by
  letI : MeasurableSpace (Set.range T) := borel _
  obtain ⟨C,hC,_,hup⟩ := h
  let j := Fintype.card (AnyRow.Index (k+1) (Bank.count (k+1) n))
  refine ⟨max 1 (Upper.pointConstant j C), lt_max_of_lt_left zero_lt_one, ?_⟩
  intro N hn
  have hne : Nonempty {θ : Θ // 0 ≤ factorGap M.hm (M.D θ)} :=
    ⟨⟨Classical.arbitrary Θ,gap_nonneg M.hm _⟩⟩
  obtain ⟨_,_,_,hlevels⟩ := hup N hn
  have hp := ((hlevels (1/2) (by norm_num) (by norm_num)).2.2.2.2 0 hne).1
  rw [← point_reindex (sample M N) (inRange T) (onto M), ← at_zero k hn]
  refine le_trans hp (mul_le_mul_of_nonneg_right (le_max_right _ _) ?_)
  rw [at_zero k hn]
  positivity

variable [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- Corollary 5.1, all positive sample sizes, allowing singular noise. -/
theorem upper :
    PointUpper M (fun θ => factorMultiset (M.D θ)) ∧
    PointUpper M (fun θ => rayMultiset (M.D θ)) ∧
    PointUpper M (fun θ => factorSet (M.D θ)) ∧
    PointUpper M (fun θ => raySet (M.D θ)) := by
  obtain ⟨_, _, a, b, c, d⟩ := Paper.upper M zero_lt_one
  exact ⟨of_bank _ _ a, of_bank _ _ b, of_bank _ _ c, of_bank _ _ d⟩

/-- Theorem 2.1(iii) and Corollary 5.1, both rates on the original parameter type. -/
theorem sharp (hfull : Full.Unrestricted M) (hnoise : Full.PositiveNoise M)
    {α : ℝ} (hα : 0 < α) (hh : α < 1/2) :
    Sharp M (fun θ => factorMultiset (M.D θ)) α ∧
    Sharp M (fun θ => rayMultiset (M.D θ)) α ∧
    Sharp M (fun θ => factorSet (M.D θ)) α ∧
    Sharp M (fun θ => raySet (M.D θ)) α := by
  obtain ⟨a,b,c,d⟩ := Full.sharp M hfull hnoise hα hh
  exact ⟨of_rates _ _ a, of_rates _ _ b, of_rates _ _ c, of_rates _ _ d⟩

end Calibration.Unrestricted
