import Calibration.AnyRow
import Calibration.Plane
import Calibration.Tensor

/-!
# The bank of size min(J_dir, J_ten)

In the only case where the tensor count wins, n = 2, ordinary univariate
interpolation of the scaled directional power sums supplies the entire
direct-bank comparison. No extra frequencies are measured.
-/
noncomputable section
namespace Calibration.Bank
open MeasureTheory Directions Tensor Independent AnyRow Matching Upper Rates Testing Targets Support

variable {m n q : ℕ}

def count (m n : ℕ) := min (directCount m n) (tensorCount m n)

theorem cardinality (m n : ℕ) :
    Fintype.card (Index m (count m n)) =
      min ((2*2^m-1)*directCount m n) ((2*2^m-1)*tensorCount m n) := by
  simp only [Index, Fintype.card_prod, Fintype.card_fin, count]
  rw [mul_comm, mul_min_of_nonneg _ _ (Nat.zero_le _)]

theorem enough (m : ℕ) (hn : 2 ≤ n) : 2*m*(n-1) < count m n := by
  apply lt_min _ (plenty hn)
  unfold directCount
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)))

theorem transport {t : Fin q → ℝ} (ht : Function.Injective t) (hm : 2 ≤ m)
    (hn : 2 ≤ n) (hq : q = count m n) :
    ∃ (u : Fin (directCount m n) → ℝ) (L : ℝ), Function.Injective u ∧ 0 ≤ L ∧
      ∀ (D D' : Fin m → Vec n) (a b : ℝ) (k : ℕ), k ≤ 2*m+1 →
      ∀ η : ℝ, 0 ≤ η →
        (∀ i, |a * projectedSum (unitRow n (t i)) D k -
            b * projectedSum (unitRow n (t i)) D' k| ≤ η) →
        ∀ j, |a * projectedSum (unitRow n (u j)) D k -
            b * projectedSum (unitRow n (u j)) D' k| ≤ L * η := by
  by_cases h : n = 2
  · subst n
    rw [count, min_eq_right (smaller_two hm).le, count_two] at hq
    subst q
    let u := fun i : Fin (directCount m 2) => (i.val:ℝ)+1
    obtain ⟨L,hL,htransfer⟩ := Plane.transfer ht u
    exact ⟨u,L,(positive_nodes _).1,hL,htransfer⟩
  · rw [count, min_eq_left (smaller_high (by omega : 3 ≤ n)).le] at hq
    subst q
    refine ⟨t,1,ht,zero_le_one,?_⟩
    intro D D' a b k _ η _ hrow j
    simpa using hrow j

variable {Θ Ω Y : Type*} [TopologicalSpace Θ] [MeasurableSpace Ω] [NeZero m]
    (M : Model Θ Ω m n) {c : ℝ} {t : Fin (count m n) → ℝ} [MetricSpace Y]

def gap (θ : Θ) := factorGap M.hm (M.D θ)

def Holds (c : ℝ) (t : Fin (count m n) → ℝ) (T : Θ → Y) : Prop :=
  letI : MeasurableSpace (Set.range T) := borel _
  let target := inRange T
  let j := Fintype.card (Index m (count m n))
  let b := bank M c t
  ∃ C : ℝ, 0 ≤ C ∧ Inverse b target (gap M) m C ∧
    ∀ α : ℝ, 0 < α → α < 1 → ∀ N : ℕ, 0 < N →
      let h := radius j N α
      let law := fun θ => Measure.pi (fun _ : Fin N => M.law θ)
      let z := empirical (N := N) (cosine (phase n (m:=m) c t))
      let R := fun ω => region b target h (z ω)
      (∃ est : (Index m (count m n) → ℝ) → Set.range T,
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

variable [Nonempty Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

set_option maxHeartbeats 1800000 in
theorem for_target (hc : 0 < c) (ht : Function.Injective t)
    {T : Θ → Y} {L : ℝ} (hT : Continuous T) (hL : 0 ≤ L)
    (hlift : ∀ θ u (π : Equiv.Perm (Fin m)) (R : ℝ),
      (∀ j, dist (factor (M.D θ j)) (factor (M.D u (π j))) ≤ R) →
        dist (T θ) (T u) ≤ L * R) :
    Holds M c t T := by
  letI : MeasurableSpace (Set.range T) := borel _
  letI : BorelSpace (Set.range T) := ⟨rfl⟩
  letI : ∀ θ, IsProbabilityMeasure (M.law θ) := fun θ => by
    letI := M.probability θ
    exact isProbabilityMeasure_map (signal_measurable (M.source θ) (M.D θ)).aemeasurable
  have hq := enough m M.hn
  have hr : 0 < (2:ℕ)^m := by positivity
  letI : Nonempty (Index m (count m n)) := ⟨⟨⟨0,by omega⟩,⟨0,by omega⟩⟩⟩
  have hm : 0 < m := by have := M.hm; omega
  have hn : 0 < n := by have := M.hn; omega
  obtain ⟨H,C,hH,hC,hp,hs⟩ := AnyRow.all_rows M hc ht hq
  obtain ⟨u,F,hu,hF,htr⟩ := transport ht M.hm M.hn rfl
  obtain ⟨K,hK,hi⟩ := Matching.direct_inverse
    (isCompact_range M.activation_continuous) (Set.range_nonempty M.p)
    (Set.range_subset_iff.mpr M.activation) hm hn M.hg hL (mul_nonneg hF hC) hH u hu
    M.D M.p (bank M c t) (inRange T) (gap M) M.gains (fun _ => Set.mem_range_self _)
    (fun θ v π R hπ => hlift θ v π R hπ)
    (fun θ _ _ hne => gap_le M.hm (M.D θ) hne) hp (by
      intro θ v i k hk hk'
      rw [mul_assoc]
      exact htr _ _ _ _ k hk' _ (mul_nonneg hC dist_nonneg)
        (fun j => hs θ v j k hk hk') i)
  refine ⟨K,hK,hi,?_⟩
  intro α ha ha' N hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hT' := continuous_inRange T hT
  have hb := AnyRow.bank_continuous M hc t
  have hφ := AnyRow.phase_measurable n (m:=m) c t
  constructor
  · exact cosine_adaptive M.law _ hφ hm hN' hK ha ha' hb hT' hi
  · intro Δ hne
    letI : Nonempty {θ : Θ // Δ ≤ gap M θ} := hne
    exact cosine_upper M.law _ hφ (@Subtype.val Θ (fun θ => Δ ≤ gap M θ))
      (fun θ => θ.property) hm hN' hK ha ha' hb hT' hi

/-- Both theorems, parts (i) and (ii), plus the minimax upper bounds.
The prescribed minimum-size bank of the paper works with the same
frequencies for all four metrics and all sample sizes. -/
theorem all_four (hc : 0 < c) (ht : Function.Injective t) :
    (∃ H : ℝ, 0 ≤ H ∧ ∀ θ v, |M.p v - M.p θ| ≤ H * dist (bank M c t θ) (bank M c t v)) ∧
    Holds M c t (fun θ => factorMultiset (M.D θ)) ∧
    Holds M c t (fun θ => rayMultiset (M.D θ)) ∧
    Holds M c t (fun θ => factorSet (M.D θ)) ∧
    Holds M c t (fun θ => raySet (M.D θ)) := by
  obtain ⟨H,_,hH,_,hp,_⟩ := AnyRow.all_rows M hc ht (enough m M.hn)
  have hg := fun θ j => (M.gains θ j).1
  have hn := fun θ j => M.hg.trans_le (hg θ j)
  have hL : 0 ≤ (Real.sqrt 2)⁻¹ * (2/M.g^2) := by positivity
  exact ⟨⟨H,hH,hp⟩,for_target M hc ht (factor_multiset_continuous M.dictionary_continuous)
      zero_le_one (Targets.factor_lift M.D),
    for_target M hc ht (ray_multiset_continuous M.dictionary_continuous hn)
      hL (Targets.ray_lift M.hg M.D hg),
    for_target M hc ht (factor_set_continuous M.dictionary_continuous)
      zero_le_one (Support.factor_lift M.D),
    for_target M hc ht (ray_set_continuous M.dictionary_continuous hn)
      hL (Support.ray_lift M.hg M.D hg)⟩

end Calibration.Bank
