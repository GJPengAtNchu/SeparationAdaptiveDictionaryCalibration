import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sign separation for the ordered matching in Lemma 3.3.
After deleting zero increments, opposite orientations force two consecutive
open matching intervals to be disjoint. A node at the left endpoint of
the new interval reverses the required sign on the old prefix. -/
noncomputable section
open Finset
namespace Calibration.Nodes
variable {m : ℕ} {lo hi : ℝ} {a b : Fin m → ℝ}

def oriented (a b : Fin m → ℝ) (s : Finset (Fin m)) (u : Finset ℝ) (σ : ℝ) :=
  ∀ j ∈ s, ∀ x : ℝ, x ∈ Set.Ioo (min (a j) (b j)) (max (a j) (b j)) →
    0 < (a j - b j) * (σ * ∏ t ∈ u, (x-t))

private theorem signs (ha : ∀ j, a j ∈ Set.Icc lo hi) (hb : ∀ j, b j ∈ Set.Icc lo hi)
    (hsa : Monotone a) (hsb : Monotone b)
    (s : Finset (Fin m)) (hs : ∀ j ∈ s, a j ≠ b j) (hsn : s.Nonempty) :
    ∃ (u : Finset ℝ) (σ : ℝ), |σ| = 1 ∧ u.card < s.card ∧
    (∀ t ∈ u, lo ≤ t ∧ t ≤ min (a (s.max' hsn)) (b (s.max' hsn))) ∧
    0 < (a (s.max' hsn) - b (s.max' hsn)) * σ ∧ oriented a b s u σ := by
  induction s using Finset.induction_on_max with
  | h0 => simp at hsn
  | step j s hj ih =>
    have hj' := hs j (mem_insert_self _ _)
    have hnot : j ∉ s := fun h => lt_irrefl j (hj j h)
    have hmax : (insert j s).max' hsn = j := by
      apply le_antisymm _ (le_max' _ _ (mem_insert_self _ _))
      apply max'_le
      intro l hl
      rcases mem_insert.mp hl with rfl | h
      · exact le_rfl
      · exact (hj l h).le
    rw [hmax, card_insert_of_not_mem hnot]
    by_cases hn : s.Nonempty
    · obtain ⟨u, σ, hσ, hcard, hu, hpos, hor⟩ :=
        ih (fun l hl => hs l (mem_insert_of_mem hl)) hn
      let k := s.max' hn
      have hkj : k ≤ j := (hj k (s.max'_mem hn)).le
      have hsm := min_le_min (hsa hkj) (hsb hkj)
      have hu' (t : ℝ) (ht : t ∈ u) : t ≤ min (a j) (b j) := (hu t ht).2.trans hsm
      have hpr (x : ℝ) (hx : min (a j) (b j) < x) :
          0 < ∏ t ∈ u, (x-t) := prod_pos fun t ht => sub_pos.mpr ((hu' t ht).trans_lt hx)
      rcases lt_or_ge 0 ((a j - b j) * σ) with h | h
      · refine ⟨u, σ, hσ, by omega, fun t ht => ⟨(hu t ht).1, hu' t ht⟩, h, ?_⟩
        intro l hl x hx
        rcases mem_insert.mp hl with rfl | hl
        · rw [← mul_assoc]
          exact mul_pos h (hpr x hx.1)
        · exact hor l hl x hx
      have hnz : σ ≠ 0 := by intro he; simp [he] at hσ
      have hneg := lt_of_le_of_ne h (mul_ne_zero (sub_ne_zero.mpr hj') hnz)
      let r := min (a j) (b j)
      have hsep : max (a k) (b k) ≤ r := by
        change 0 < (a k - b k) * σ at hpos
        rcases mul_pos_iff.mp hpos with hp | hp
        · have he := neg_of_mul_neg_left hneg hp.2.le
          simpa only [r, max_eq_left (sub_pos.mp hp.1).le, min_eq_left (sub_neg.mp he).le]
            using hsa hkj
        · have he := pos_of_mul_neg_left hneg hp.2.le
          simpa only [r, max_eq_right (sub_neg.mp hp.1).le, min_eq_right (sub_pos.mp he).le]
            using hsb hkj
      have hkne : min (a k) (b k) < max (a k) (b k) := by
        rcases lt_or_gt_of_ne (hs k (mem_insert_of_mem (s.max'_mem hn))) with hlt | hlt
        · simpa only [min_eq_left hlt.le, max_eq_right hlt.le]
        · simpa only [min_eq_right hlt.le, max_eq_left hlt.le]
      have hru : r ∉ u := fun hr => (not_lt_of_ge (hu r hr).2) (hkne.trans_le hsep)
      have hp' : 0 < (a j - b j) * -σ := by rw [mul_neg]; exact neg_pos.mpr hneg
      refine ⟨insert r u, -σ, by rwa [abs_neg], by rw [card_insert_of_not_mem hru]; omega,
        ?_, hp', ?_⟩
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact ⟨le_min (ha j).1 (hb j).1, le_rfl⟩
        · exact ⟨(hu t ht).1, hu' t ht⟩
      · intro l hl x hx
        rw [prod_insert hru]
        rcases mem_insert.mp hl with rfl | hl
        · rw [← mul_assoc]
          exact mul_pos hp' (mul_pos (sub_pos.mpr hx.1) (hpr x hx.1))
        · have hlk : l ≤ k := s.le_max' l hl
          have hxr := hx.2.trans_le ((max_le_max (hsa hlk) (hsb hlk)).trans hsep)
          convert mul_pos (hor l hl x hx) (sub_pos.mpr hxr) using 1
          ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      rcases lt_or_gt_of_ne hj' with h | h
      · refine ⟨∅, -1, by norm_num, by simp, by simp, by linarith, ?_⟩
        simp only [oriented, insert_empty_eq, mem_singleton, forall_eq, prod_empty, mul_one]
        intros; linarith
      · refine ⟨∅, 1, by norm_num, by simp, by simp, by linarith, ?_⟩
        simp only [oriented, insert_empty_eq, mem_singleton, forall_eq, prod_empty, mul_one]
        intros; linarith

private theorem pad (ha : ∀ j, a j ∈ Set.Icc lo hi) (hb : ∀ j, b j ∈ Set.Icc lo hi)
    (hl : lo ≤ hi) (s : Finset (Fin m)) (u : Finset ℝ) (σ : ℝ) (hσ : |σ| = 1)
    (hu : ∀ t ∈ u, t ∈ Set.Icc lo (hi+1)) (hor : oriented a b s u σ) (n : ℕ) :
    ∃ (v : Finset ℝ) (τ : ℝ), |τ| = 1 ∧ v.card = u.card + n ∧
      (∀ t ∈ v, t ∈ Set.Icc lo (hi+1)) ∧ oriented a b s v τ := by
  induction n with
  | zero => exact ⟨u, σ, hσ, rfl, hu, hor⟩
  | succ n ih =>
    obtain ⟨v, τ, ht, hv, hv', ho⟩ := ih
    have hi' := Set.Ioo_infinite (show hi < hi + 1 by linarith)
    obtain ⟨r, hr, hr'⟩ := Set.not_subset.mp (show ¬ Set.Ioo hi (hi+1) ⊆ (v : Set ℝ)
      from fun h => hi' (v.finite_toSet.subset h))
    have hrv : r ∉ v := hr'
    refine ⟨insert r v, -τ, by rwa [abs_neg], by rw [card_insert_of_not_mem hrv, hv]; omega,
      ?_, ?_⟩
    · intro t ht'
      rcases mem_insert.mp ht' with rfl | hh
      · exact ⟨hl.trans hr.1.le, hr.2.le⟩
      · exact hv' t hh
    · intro j hj x hx
      have hxr := (hx.2.trans_le (max_le (ha j).2 (hb j).2)).trans hr.1
      rw [prod_insert hrv]
      convert mul_pos (ho j hj x hx) (sub_pos.mpr hxr) using 1
      ring

/-- Choose m-1 distinct nodes. Unused nodes are placed above the original interval. -/
theorem signed_nodes {m : ℕ} {lo hi : ℝ} (hm : 0 < m) (a b : Fin m → ℝ)
    (ha : ∀ j, a j ∈ Set.Icc lo hi) (hb : ∀ j, b j ∈ Set.Icc lo hi)
    (hsa : Monotone a) (hsb : Monotone b) (i : Fin m) :
    ∃ (z : Fin m → ℝ) (σ : ℝ), |σ| = 1 ∧
      (∀ j, j ≠ i → z j ∈ Set.Icc lo (hi+1)) ∧
      (∀ j l, j ≠ i → l ≠ i → j ≠ l → z j ≠ z l) ∧
      (∀ j (x : ℝ), x ∈ Set.Ioo (min (a j) (b j)) (max (a j) (b j)) →
        0 < (a j - b j) * (σ * ∏ l ∈ Finset.univ.erase i, (x - z l))) := by
  let s := univ.filter fun j => a j ≠ b j
  have hl : lo ≤ hi := (ha i).1.trans (ha i).2
  have base : ∃ (u : Finset ℝ) (σ : ℝ), |σ| = 1 ∧ u.card < m ∧
      (∀ t ∈ u, t ∈ Set.Icc lo (hi+1)) ∧ oriented a b s u σ := by
    by_cases h : s.Nonempty
    · obtain ⟨u, σ, hσ, hu, hmem, _, ho⟩ :=
        signs ha hb hsa hsb s (fun _ hj => (mem_filter.mp hj).2) h
      have hc : s.card ≤ m := by simpa using card_le_univ s
      refine ⟨u, σ, hσ, hu.trans_le hc, ?_, ho⟩
      intro t ht
      exact ⟨(hmem t ht).1, (hmem t ht).2.trans
        ((min_le_left _ _).trans ((ha _).2.trans (by linarith)))⟩
    · exact ⟨∅, 1, by norm_num, by simpa, by simp, fun j hj => (h ⟨j,hj⟩).elim⟩
  obtain ⟨u, σ, hσ, hcard, hu, ho⟩ := base
  obtain ⟨v, τ, ht, hv, hv', hor⟩ := pad ha hb hl s u σ hσ hu ho (m-1-u.card)
  let T := univ.erase i
  have hc : T.card = v.card := by
    have he : T.card = m-1 := by simp [T]
    omega
  let e := Finset.equivOfCardEq hc
  let z := fun j => if h : j ∈ T then (e ⟨j, h⟩).val else lo
  have hz (j) (hj : j ∈ T) : z j = (e ⟨j, hj⟩).val := dif_pos hj
  have hT (j) (hj : j ≠ i) : j ∈ T := mem_erase.mpr ⟨hj,mem_univ _⟩
  refine ⟨z, τ, ht, fun j hj => ?_, fun j l hj hl' hne => ?_, fun j x hx => ?_⟩
  · rw [hz _ (hT j hj)]
    exact hv' _ (e _).property
  · rw [hz _ (hT j hj), hz _ (hT l hl')]
    exact fun h => hne (congrArg Subtype.val (e.injective (Subtype.ext h)))
  · have hj : j ∈ s := mem_filter.mpr ⟨mem_univ _, by
      intro he
      simp [he] at hx⟩
    have hp : (∏ l ∈ T, (x - z l)) = ∏ t ∈ v, (x - t) := by
      rw [← Finset.prod_coe_sort T, ← Finset.prod_coe_sort v]
      exact Fintype.prod_equiv e _ _ (fun y => by rw [hz _ y.property])
    change 0 < (a j-b j) * (τ * ∏ l ∈ T, (x-z l))
    rw [hp]
    exact hor j hj x hx
end Calibration.Nodes
